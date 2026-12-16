"""Expansion of entity instances, paths, and quantifiers into formulas over finite variables."""

import operator
from collections import Counter
from dataclasses import dataclass, fields, is_dataclass, replace
from itertools import product
from typing import assert_never

from .compose import apply_events
from .model import (
    And,
    Atom,
    Binding,
    Can,
    Change,
    Count,
    EnumDefinition,
    Eventually,
    Exists,
    ForAll,
    Formula,
    Handling,
    Implies,
    InSet,
    Machine,
    Mentions,
    Module,
    Not,
    Or,
    Parameter,
    Premise,
    Request,
    Transition,
    is_number,
)

MAXIMUM_SCOPE = 6
COMPARISONS = {
    "=": operator.eq, "!=": operator.ne, "<": operator.lt, "<=": operator.le, ">": operator.gt, ">=": operator.ge,
}
NONE = "none"
THIS = "this"

Problem = tuple[str, str, int, tuple[str, ...]]
Assignment = tuple[str, str]


@dataclass(frozen=True)
class Leaf:
    kind: str
    text: str
    type: str = ""
    # A constant that stands for a parameter of an event keeps every value that the parameter ranges over.
    domain: tuple[str, ...] = ()


@dataclass
class Choice:
    """The assignments of one change that depend on the case, of which a case takes one alternative or none."""

    alternatives: list[tuple[Formula, list[Assignment]]]
    # The condition under which one alternative always holds, or None when every alternative can fail together.
    covered: Formula | None = None


def chosen_variable(owner: str, event: str, parameter: str) -> str:
    """Names the variable that holds the value an actor chooses for a parameter of an event of the owner machine or of no machine."""
    return ".".join(part for part in (owner, event, parameter) if part)


class ExpansionError(Exception):
    def __init__(self, message: str, *subject: str):
        super().__init__(message)
        self.subject = subject


def truth(value: bool) -> Formula:
    return And([]) if value else Or([])


def conjunction(parts: list[Formula]) -> Formula:
    return parts[0] if len(parts) == 1 else And(parts)


def decided(formula: Formula) -> bool | None:
    if isinstance(formula, Not):
        inner = decided(formula.operand)
        return None if inner is None else not inner
    if isinstance(formula, Implies):
        return decided(Or([Not(formula.premise), formula.conclusion]))
    if isinstance(formula, (And, Or)):
        deciding = isinstance(formula, Or)
        parts = [decided(operand) for operand in formula.operands]
        if deciding in parts:
            return deciding
        return None if None in parts else not deciding
    return None


def flattened(formula: Formula) -> list[Formula]:
    """Returns the formulas that all hold exactly when the formula holds."""
    if isinstance(formula, And):
        return [part for operand in formula.operands for part in flattened(operand)]
    return [formula]


def implied(formula: Formula, held: list[Formula]) -> bool:
    """Tells whether the formula holds whenever the held formulas do, by their structure alone, so a False answer promises nothing."""
    if formula in held:
        return True
    if isinstance(formula, And):
        return all(implied(operand, held) for operand in formula.operands)
    if isinstance(formula, Or):
        return any(implied(operand, held) for operand in formula.operands)
    return False


def joined(choices: list[Choice]) -> list[Choice]:
    """Returns the choices with those that depend on one condition as one choice, so a clause is copied once for the condition."""
    result: list[Choice] = []
    for choice in choices:
        single = len(choice.alternatives) == 1 and choice.covered is None
        same = next(
            (
                kept
                for kept in result
                if single and len(kept.alternatives) == 1 and kept.covered is None and kept.alternatives[0][0] == choice.alternatives[0][0]
            ),
            None,
        )
        if same is None:
            result.append(Choice(list(choice.alternatives), choice.covered))
        else:
            condition, assignments = same.alternatives[0]
            same.alternatives[0] = (condition, [*assignments, *choice.alternatives[0][1]])
    return result


def settled(conditions: list[Formula]) -> list[Formula] | None:
    """Returns the conditions without those that always hold, or None when one never holds."""
    if any(decided(condition) is False for condition in conditions):
        return None
    return [condition for condition in conditions if decided(condition) is not True]


def terms(formula: Formula) -> list[str]:
    if isinstance(formula, Atom):
        return [formula.left, formula.right]
    if isinstance(formula, InSet):
        return [formula.left]
    if isinstance(formula, (Not, Can, Eventually)):
        return terms(formula.operand)
    if isinstance(formula, (And, Or)):
        return [term for operand in formula.operands for term in terms(operand)]
    if isinstance(formula, Implies):
        return terms(formula.premise) + terms(formula.conclusion)
    if isinstance(formula, (ForAll, Exists)):
        return terms(formula.body)
    if isinstance(formula, Count):
        return [*terms(formula.body), formula.bound]
    assert_never(formula)


def module_formulas(module: Module) -> list[Formula]:
    """Returns every formula that the statements, clauses, and runs of a module hold."""
    formulas = [condition for rule in module.rules for condition in rule.conditions]
    formulas += [item.formula for item in (*module.invariants, *module.premises, *module.assertions)]
    formulas += [condition for scenario in module.scenarios for condition in scenario.given]
    for owner in (*module.machines, *module.requests):
        formulas += [condition for item in (*owner.transitions, *owner.handlings) for condition in item.conditions]
        formulas += [change.condition for item in owner.transitions for change in item.changes if change.condition is not None]
    return formulas


def at_least(bodies: list[Formula]) -> list[Formula]:
    """Returns, at each position k from 0 to one past the number of bodies, a formula that holds when at least k of the bodies hold."""
    # Each pass adds one body in front of the suffix that the previous pass covered, so the formulas share the suffix formulas.
    following = [truth(True)] + [truth(False)] * (len(bodies) + 1)
    for body in reversed(bodies):
        following = [truth(True)] + [Or([And([body, following[k - 1]]), following[k]]) for k in range(1, len(bodies) + 2)]
    return following


def quantifiers(formula: Formula) -> list[ForAll | Exists | Count]:
    if isinstance(formula, (ForAll, Exists, Count)):
        return [formula, *quantifiers(formula.body)]
    if isinstance(formula, (Not, Can, Eventually)):
        return quantifiers(formula.operand)
    if isinstance(formula, (And, Or)):
        return [found for operand in formula.operands for found in quantifiers(operand)]
    if isinstance(formula, Implies):
        return quantifiers(formula.premise) + quantifiers(formula.conclusion)
    if isinstance(formula, (Atom, InSet)):
        return []
    assert_never(formula)


class Expander:
    def __init__(self, module: Module):
        self.module = module
        self.problems: list[Problem] = []
        self.entities = {}
        for entity in module.entities:
            self.entities.setdefault(entity.name, entity)
        self.enums = {}
        for enum in module.enums:
            self.enums.setdefault(enum.name, enum)
        self.atoms: dict[str, list[str]] = {}
        for name, count in module.scopes.items():
            line = module.scope_lines[name]
            if name not in self.entities:
                self.problems.append(("UNDEFINED", f"entity {name} of the scope is not defined", line, (name,)))
            elif count < 1:
                self.problems.append(("SYNTAX", f"the scope of {name} must be at least 1", line, (name,)))
            elif count > MAXIMUM_SCOPE:
                self.problems.append(("TOO_LARGE", f"the scope of {name} must be between 1 and {MAXIMUM_SCOPE}", line, (name,)))
            else:
                self.atoms[name] = [f"{name}{number}" for number in range(1, count + 1)]
        self.atom_types = {atom: name for name, atoms in self.atoms.items() for atom in atoms}
        self.bound: dict[str, dict[str, Machine]] = {}
        self.constants = {}
        for constant in module.constants:
            self.constants.setdefault(constant.name, constant)
        self.globals = set(self.enums) | set(self.constants)
        self.unbound: dict[str, Machine] = {}
        for machine in module.machines:
            if machine.entity in self.atoms:
                self.bound.setdefault(machine.entity, {})[machine.name] = machine
            else:
                self.globals |= {machine.name, *machine.counters}
                self.unbound.setdefault(machine.name, machine)
        # The definitions keep an imported machine that the checks leave out, so a change to it is still refused as read-only.
        self.machine_lines: dict[str, int] = {}
        for kind, name, line in module.definitions:
            if kind == "machine":
                self.machine_lines.setdefault(name, line)
        self.variables: dict[str, EnumDefinition] = {}
        self.rigid: list[str] = []
        self.mutable: dict[str, str] = {}
        self.bounds: list[Premise] = []
        cuts = self.count_cuts(module)
        for constant in self.constants.values():
            # Every value at or above the cut gives each count comparison the same truth, so the cut stands for all of them.
            high = min(constant.high, max(constant.low, cuts[constant.name])) if constant.name in cuts else constant.high
            values = [str(number) for number in range(constant.low, high + 1)]
            self.variables[constant.name] = EnumDefinition(constant.line, constant.name, values)
            self.rigid.append(constant.name)
        self.choices: dict[tuple[str, str], list[tuple[Parameter, list[Leaf]]]] = {}
        events = [(machine.name, event, listed) for machine in module.machines for event, listed in machine.parameters.items()]
        events += [("", request.name, request.parameters) for request in module.requests if request.parameters]
        for owner, event, listed in events:
            if (owner, event) not in self.choices:
                self.choices[(owner, event)] = [(parameter, self.arguments(owner, event, parameter)) for parameter in listed]

    def arguments(self, owner: str, event: str, parameter: Parameter) -> list[Leaf]:
        """Returns a constant for each value that a parameter ranges over and declares the variable that holds the chosen one."""
        title = f"{owner}.{event}" if owner else event
        base = parameter.type.removesuffix("?")
        subject = (title, parameter.name, base)
        values: list[str] = []
        if base in self.enums:
            values = [*self.enums[base].values, *([NONE] if parameter.type.endswith("?") else [])]
        elif base in self.atoms:
            values = list(self.atoms[base])
            if parameter.type.endswith("?"):
                message = f"parameter {parameter.name} of {title} ranges over the instances of {base}, so it takes no ?"
                self.problems.append(("UNDEFINED", message, parameter.line, subject))
        elif base in self.entities:
            message = f"entity {base} of parameter {parameter.name} of {title} has no scope"
            self.problems.append(("UNDEFINED", message, parameter.line, subject))
        else:
            message = f"{base} of parameter {parameter.name} of {title} is not an enum or a scoped entity"
            self.problems.append(("UNDEFINED", message, parameter.line, subject))
        if values:
            variable = chosen_variable(owner, event, parameter.name)
            self.variables[variable] = EnumDefinition(parameter.line, variable, values)
        return [Leaf("const", value, base, tuple(values)) for value in values]

    def combinations(
        self, owner: str, event: str, formulas: list[Formula], paths: list[str]
    ) -> list[tuple[list[Formula], dict[str, Leaf]]] | None:
        """Returns the conditions that name the values and the bindings of each combination of the parameters that a clause reads.

        A clause that reads no parameter gets None.
        """
        heads = {term.split(".")[0] for formula in formulas for term in terms(formula)}
        heads |= {path.split(".")[0] for path in paths}
        read = [(parameter, leaves) for parameter, leaves in self.choices.get((owner, event), []) if parameter.name in heads]
        if not read:
            return None
        result = []
        for chosen in product(*(leaves for _, leaves in read)):
            named = [Atom(chosen_variable(owner, event, parameter.name), "=", leaf.text) for (parameter, _), leaf in zip(read, chosen)]
            result.append((named, {parameter.name: leaf for (parameter, _), leaf in zip(read, chosen)}))
        return result

    def count_cuts(self, module: Module) -> dict[str, int]:
        """Returns, for each constant that only the bounds of counts read, one more than the largest number that those counts reach."""
        formulas = module_formulas(module)
        reads = Counter(term for formula in formulas for term in terms(formula))
        for machine in module.machines:
            reads.update(machine.counter_bounds.values())
        counts = [found for formula in formulas for found in quantifiers(formula) if isinstance(found, Count)]
        domains = {found.enum for formula in formulas for found in quantifiers(formula)}
        cuts: dict[str, int] = {}
        for name in self.constants:
            bounding = [found for found in counts if found.bound == name]
            sizes = [self.values_of(found.enum) for found in bounding]
            if not bounding or reads[name] != len(bounding) or name in domains or any(size is None for size in sizes):
                continue
            cuts[name] = max(len(size) for size in sizes if size is not None) + 1
        return cuts

    def maximum(self, machine: Machine, counter: str) -> int:
        constant = self.constants.get(machine.counter_bounds.get(counter, ""))
        return constant.high if constant is not None else machine.counters[counter]

    def domain(self, name: str) -> list[str] | None:
        if name in self.variables:
            return self.variables[name].values
        for machine in self.module.machines:
            if machine.entity in self.atoms:
                continue
            if machine.name == name:
                return list(machine.states)
            if name in machine.counters:
                return [str(number) for number in range(self.maximum(machine, name) + 1)]
        return None

    def relational(self, formula: Formula) -> bool:
        return (
            any("." in term or term == THIS for term in terms(formula))
            or any(isinstance(found, (Exists, Count)) or found.enum in self.entities for found in quantifiers(formula))
        )

    def variable(self, atom: str, name: str, line: int) -> Leaf:
        entity = self.atom_types[atom]
        full = f"{atom}.{name}"
        fields = dict(self.entities[entity].fields)
        machines = self.bound.get(entity, {})
        if name in fields:
            base = fields[name].removesuffix("?")
            if base in self.enums:
                domain = list(self.enums[base].values)
            elif base in self.atoms:
                domain = list(self.atoms[base])
            elif base in self.entities:
                raise ExpansionError(f"{entity}.{name} refers to {base}, which has no scope", entity, name)
            else:
                raise ExpansionError(f"{entity}.{name} has the type {fields[name]}, which a formula cannot read", entity, name)
            if fields[name].endswith("?"):
                domain.append(NONE)
            self.variables.setdefault(full, EnumDefinition(line, full, domain))
            if name in self.entities[entity].fixed and full not in self.rigid:
                self.rigid.append(full)
            start = self.entities[entity].starts.get(name)
            if start is not None and start not in domain:
                raise ExpansionError(f"initial value {start} is not a value of {entity}.{name}", entity, name, start)
            if start is not None:
                self.mutable[full] = start
            return Leaf("var", full, base, tuple(domain))
        if name in machines:
            return Leaf("var", full, f"{entity}.{name}", tuple(machines[name].states))
        for machine in machines.values():
            if name in machine.counters:
                values = tuple(str(number) for number in range(self.maximum(machine, name) + 1))
                return Leaf("var", full, "counter", values)
        raise ExpansionError(f"{entity} has no field, machine, or counter named {name}", entity, name)

    def expand_term(self, text: str, environment: dict[str, Leaf], line: int) -> list[tuple[list[Formula], Leaf]]:
        head, *rest = text.split(".")
        if head in environment:
            leaf = environment[head]
        elif head in self.atom_types:
            leaf = Leaf("const", head, self.atom_types[head])
        elif not rest:
            return [([], Leaf("name", head))]
        else:
            raise ExpansionError(f"{head} in {text} is not a bound variable or an entity instance", text, head)
        results: list[tuple[list[Formula], Leaf]] = [([], leaf)]
        for name in rest:
            following = []
            for conditions, leaf in results:
                if leaf.type not in self.atoms:
                    raise ExpansionError(f"{name} in {text} is read from a value that is not an entity instance", text, name)
                if leaf.kind == "const":
                    following.append((conditions, self.variable(leaf.text, name, line)))
                    continue
                for value in leaf.domain:
                    if value != NONE:
                        step = [*conditions, Atom(leaf.text, "=", value)]
                        following.append((step, self.variable(value, name, line)))
            results = following
        return results

    def holds_value(self, variable: str, value: str) -> Formula:
        # A value that shares its name with a variable stays a value inside a set, because a comparison reads such a name as the variable.
        return InSet(variable, [value]) if value in self.globals else Atom(variable, "=", value)

    def equal(self, left: Leaf, right: Leaf) -> Formula:
        if left.kind == "name" and right.kind == "name":
            for variable, value in ((left.text, right.text), (right.text, left.text)):
                if variable in self.globals and value in (self.values_of(variable) or []):
                    return self.holds_value(variable, value)
            return Atom(left.text, "=", right.text)
        if left.kind != "var" and right.kind == "var" or left.kind == "name":
            left, right = right, left
        if left.kind == "var" and right.kind == "var":
            if left.type != right.type:
                raise ExpansionError(f"{left.text} and {right.text} hold values of different types", left.text, right.text)
            shared = [value for value in left.domain if value in right.domain and value != NONE]
            return Or([And([Atom(left.text, "=", value), Atom(right.text, "=", value)]) for value in shared])
        if left.kind == "var":
            if right.text not in left.domain:
                raise ExpansionError(f"{right.text} is not a value of {left.text}", left.text, right.text)
            return self.holds_value(left.text, right.text)
        if right.kind == "name" and right.text in self.globals:
            return Atom(right.text, "=", left.text)
        if left.kind == "const" and right.kind == "name":
            self.require_value(left.type, right.text)
        return truth(left.text == right.text)

    def values_of(self, name: str) -> list[str] | None:
        if name in self.atoms:
            return self.atoms[name]
        if name in self.enums:
            return self.enums[name].values
        return self.domain(name)

    def require_value(self, name: str, value: str) -> None:
        values = self.values_of(name)
        if values is not None and value not in values and value != NONE:
            raise ExpansionError(f"{value} is not a value of {name}", name, value)

    def relate(self, operator: str, left: Leaf, right: Leaf) -> Formula:
        if operator not in ("=", "!="):
            return Atom(left.text, operator, right.text)
        equal = self.equal(left, right)
        if operator == "=":
            return equal
        if isinstance(equal, Atom):
            return Atom(equal.left, "!=", equal.right)
        return Not(equal)

    def read_as_value(self, text: str, leaf: Leaf, other: Leaf) -> Leaf:
        """Returns the bare name of a machine that a clause reads as its own copy as a value when it is a value of the other side."""
        if "." in text or leaf.kind != "var":
            return leaf
        if other.kind == "var" and other.type != leaf.type:
            values: list[str] | tuple[str, ...] = other.domain
        elif other.kind == "name" and other.text in self.globals:
            values = self.values_of(other.text) or []
        else:
            return leaf
        return Leaf("name", text) if text in values else leaf

    def compare(self, formula: Atom, environment: dict[str, Leaf], line: int) -> Formula:
        cases = [
            conjunction(
                [
                    *left_conditions,
                    *right_conditions,
                    self.relate(
                        formula.operator,
                        self.read_as_value(formula.left, left, right),
                        self.read_as_value(formula.right, right, left),
                    ),
                ]
            )
            for left_conditions, left in self.expand_term(formula.left, environment, line)
            for right_conditions, right in self.expand_term(formula.right, environment, line)
        ]
        return cases[0] if len(cases) == 1 else Or(cases)

    def member(self, formula: InSet, environment: dict[str, Leaf], line: int) -> Formula:
        cases = []
        for conditions, leaf in self.expand_term(formula.left, environment, line):
            if leaf.kind == "var":
                for value in formula.values:
                    if value not in leaf.domain:
                        raise ExpansionError(f"{value} is not a value of {leaf.text}", leaf.text, value)
                core: Formula = InSet(leaf.text, formula.values)
            elif leaf.kind == "const":
                for value in formula.values:
                    self.require_value(leaf.type, value)
                core = truth(leaf.text in formula.values)
            else:
                core = InSet(leaf.text, formula.values)
            cases.append(conjunction([*conditions, core]))
        return cases[0] if len(cases) == 1 else Or(cases)

    def expand(self, formula: Formula, environment: dict[str, Leaf], line: int) -> Formula:
        if isinstance(formula, Atom):
            return self.compare(formula, environment, line)
        if isinstance(formula, InSet):
            return self.member(formula, environment, line)
        if isinstance(formula, (Not, Can, Eventually)):
            return type(formula)(self.expand(formula.operand, environment, line))
        if isinstance(formula, (And, Or)):
            return type(formula)([self.expand(operand, environment, line) for operand in formula.operands])
        if isinstance(formula, Implies):
            return Implies(
                self.expand(formula.premise, environment, line), self.expand(formula.conclusion, environment, line)
            )
        if not isinstance(formula, (ForAll, Exists, Count)):
            assert_never(formula)
        if (domain := self.values_of(formula.enum)) is not None:
            values = domain
        elif formula.enum in self.entities:
            raise ExpansionError(f"entity {formula.enum} of the quantifier has no scope", formula.enum)
        else:
            raise ExpansionError(f"{formula.enum} of the quantifier is not an enum or an entity", formula.enum)
        bodies = [
            self.expand(formula.body, {**environment, formula.variable: Leaf("const", value, formula.enum)}, line)
            for value in values
        ]
        if isinstance(formula, Count):
            least = at_least(bodies)
            cases = []
            for number in range(len(bodies) + 1):
                if is_number(formula.bound):
                    bounded = truth(COMPARISONS[formula.operator](number, int(formula.bound)))
                else:
                    bounded = self.compare(Atom(str(number), formula.operator, formula.bound), environment, line)
                cases.append(And([least[number], Not(least[number + 1]), bounded]))
            return Or(cases)
        return And(bodies) if isinstance(formula, ForAll) else Or(bodies)

    def formula(self, formula: Formula, environment: dict[str, Leaf], line: int, owner: tuple[str, ...]) -> Formula:
        if not environment and not self.relational(formula):
            return formula
        try:
            return self.expand(formula, environment, line)
        except ExpansionError as error:
            self.problems.append(("UNDEFINED", str(error), line, (*owner, *error.subject)))
            return truth(True)

    def formulas(
        self, formulas: list[Formula], environment: dict[str, Leaf], line: int, owner: tuple[str, ...]
    ) -> list[Formula]:
        return [self.formula(formula, environment, line, owner) for formula in formulas]

    def foreign(self, name: str, line: int) -> bool:
        declared = self.machine_lines.get(name)
        return declared is not None and self.module.locate(declared)[0] != self.module.locate(line)[0]

    def target(self, path: str, environment: dict[str, Leaf], line: int) -> tuple[Leaf, bool]:
        """Returns the variable that a change sets and whether it holds the state of a machine."""
        if "." not in path:
            machine = self.unbound.get(path)
            if machine is not None:
                return Leaf("var", path, path, tuple(machine.states)), True
            owner = next((entity for entity, machines in self.bound.items() if path in machines), None)
            if owner is not None:
                message = f"{path} belongs to entity {owner}, so a clause sets the copy of an instance, such as this.{path}"
                raise ExpansionError(message, path)
            if any(path in machine.counters for machine in self.module.machines):
                raise ExpansionError(f"counter {path} belongs to another machine, so a clause cannot set it", path)
            raise ExpansionError(f"{path} is not a machine, so a clause cannot set it", path)
        cases = self.expand_term(path, environment, line)
        conditions, leaf = cases[0]
        if len(cases) > 1 or conditions or leaf.kind != "var":
            raise ExpansionError(f"{path} is not a field of this or of an entity instance", path)
        if leaf.type == "counter":
            raise ExpansionError(f"{path} is a counter, which only a clause of its own machine sets", path)
        entity, _, name = leaf.type.partition(".")
        if name in self.bound.get(entity, {}):
            return leaf, True
        if leaf.text not in self.mutable:
            raise ExpansionError(f"{path} is not a var field, so a clause cannot set it", path)
        return leaf, False

    def copied(
        self, path: str, leaf: Leaf, value: str, environment: dict[str, Leaf], line: int
    ) -> tuple[list[tuple[list[Formula], Assignment]], bool]:
        """Returns one assignment for each value that a copied field may hold, with the comparison that names the value."""
        cases = self.expand_term(value, environment, line)
        assignments: list[tuple[list[Formula], Assignment]] = []
        for conditions, source in cases:
            if source.kind != "var" or source.type == "counter" or "." in source.type:
                raise ExpansionError(f"{value} is not a field of an instance, so a clause cannot copy it into {path}", path, value)
            if source.type != leaf.type:
                raise ExpansionError(f"{value} holds {source.type}, which is not the type of {path}", path, value)
            unfit = [option for option in source.domain if option not in leaf.domain]
            if unfit:
                raise ExpansionError(f"value {unfit[0]} of {value} is not a value of {path}", path, value, unfit[0])
            assignments += [([*conditions, Atom(source.text, "=", option)], (leaf.text, option)) for option in source.domain]
        return assignments, len(cases) == 1 and not cases[0][0]

    def change(
        self, path: str, value: str, environment: dict[str, Leaf], line: int
    ) -> tuple[list[tuple[list[Formula], Assignment]], bool]:
        """Returns the assignments of a change, each with the conditions it depends on, and whether one of them holds in every case.

        A literal value or a parameter gives one assignment without a condition, and a copied field gives one for each value it may hold.
        """
        name = path.rpartition(".")[2]
        refused = f"{path} is refused, because machine {name} is imported and a module changes only the machines it declares"
        try:
            leaf, machine = self.target(path, environment, line)
        except ExpansionError:
            if self.foreign(name, line):
                raise ExpansionError(refused, path) from None
            raise
        if machine and self.foreign(name, line):
            raise ExpansionError(refused, path)
        if "." in value:
            if machine:
                raise ExpansionError(f"a clause sets {path} to a state, not to the value of {value}", path, value)
            return self.copied(path, leaf, value, environment, line)
        argument = environment.get(value)
        if argument is not None and argument.domain:
            if machine:
                raise ExpansionError(f"a clause sets {path} to a state, not to parameter {value}", path, value)
            unfit = [option for option in argument.domain if option not in leaf.domain]
            if unfit:
                raise ExpansionError(f"value {unfit[0]} of parameter {value} is not a value of {path}", path, value, unfit[0])
            if argument.type != leaf.type:
                kind = argument.type + ("?" if NONE in argument.domain else "")
                raise ExpansionError(f"parameter {value} ranges over {kind}, which is not the type of {path}", path, value)
            value = argument.text
        if value not in leaf.domain:
            raise ExpansionError(f"{value} is not a {'state' if machine else 'value'} of {path}", path, value)
        return [([], (leaf.text, value))], True

    def updates(
        self, transition: Transition, environment: dict[str, Leaf], owner: tuple[str, ...]
    ) -> tuple[list[Assignment], list[Choice]]:
        """Returns the assignments of the changes of this and of named instances that hold in any case and those that depend on a copied value."""
        certain: list[Assignment] = []
        choices: list[Choice] = []
        for path, value in transition.updates:
            try:
                cases, whole = self.change(path, value, environment, transition.line)
            except ExpansionError as error:
                self.problems.append(("UNDEFINED", str(error), transition.line, (*owner, *error.subject)))
                continue
            if len(cases) == 1 and not cases[0][0]:
                certain.append(cases[0][1])
            else:
                alternatives = [(conjunction(conditions), [assignment]) for conditions, assignment in cases]
                choices.append(Choice(alternatives, truth(True) if whole else None))
        return certain, choices

    def bindings(self, change: Change, environment: dict[str, Leaf]) -> list[dict[str, Leaf]]:
        """Returns the environment of each combination of instances that the variables of a change for every instance name."""
        # A change of a reaction that names no instance variable sets one variable when its condition holds.
        if not change.variable:
            return [environment]
        bound = [(change.variable, change.entity), *change.others]
        for _, entity in bound:
            if entity not in self.atoms:
                reason = "has no scope" if entity in self.entities else "is not defined"
                raise ExpansionError(f"entity {entity} of the change {reason}", entity)
        return [
            {**environment, **{name: Leaf("const", atom, entity) for (name, entity), atom in zip(bound, atoms)}}
            for atoms in product(*(self.atoms[entity] for _, entity in bound))
        ]

    def every(
        self, transition: Transition, environment: dict[str, Leaf], owner: tuple[str, ...]
    ) -> tuple[list[Assignment], list[Choice]]:
        """Returns the assignments of the changes for every instance that hold in any case and those that depend on a condition or a copied value."""
        certain: list[Assignment] = []
        choices: list[Choice] = []
        for change in transition.changes:
            line = change.line or transition.line
            try:
                for inner in self.bindings(change, environment):
                    cases, whole = self.change(change.path, change.value, inner, line)
                    condition = truth(True) if change.condition is None else self.expand(change.condition, inner, line)
                    holds = decided(condition)
                    if holds is False:
                        continue
                    if len(cases) == 1 and not cases[0][0]:
                        if holds:
                            certain.append(cases[0][1])
                        else:
                            choices.append(Choice([(condition, [cases[0][1]])]))
                        continue
                    outer = [] if holds else [condition]
                    alternatives = [(conjunction([*outer, *conditions]), [assignment]) for conditions, assignment in cases]
                    choices.append(Choice(alternatives, (truth(True) if holds else condition) if whole else None))
            except ExpansionError as error:
                self.problems.append(("UNDEFINED", str(error), line, (*owner, *error.subject)))
        return certain, choices

    def values_at(self, name: str) -> list[str] | None:
        """Returns the values of a variable of the expanded module, or None for a name that is no variable."""
        if name in self.variables:
            return self.variables[name].values
        atom, _, member = name.partition(".")
        machine = self.bound.get(self.atom_types.get(atom, ""), {}).get(member)
        return list(machine.states) if machine is not None else self.domain(name)

    def excluded(self, held: list[Formula], denied: list[Formula]) -> bool:
        """Tells whether no case lets the held formulas hold while the denied ones fail.

        It compares the formulas by their structure alone, so True is certain and False promises nothing.
        """
        values: dict[str, str] = {}
        for formula in held:
            if decided(formula) is False:
                return True
            if not isinstance(formula, Atom) or formula.operator != "=":
                continue
            domain = self.values_at(formula.left)
            if domain is None or formula.right not in domain or self.values_at(formula.right) is not None:
                continue
            if values.setdefault(formula.left, formula.right) != formula.right:
                return True
        unequal = (formula for formula in held if isinstance(formula, Atom) and formula.operator == "!=")
        if any(values.get(formula.left) == formula.right for formula in unequal):
            return True
        return any(implied(formula, held) for formula in denied)

    def cells(self, conditions: list[Formula], choices: list[Choice]) -> list[tuple[list[Formula], list[Assignment]]]:
        """Returns the guard and the assignments of each way to take one alternative or none of every choice.

        It leaves out a way that no case allows, as far as the structure of the conditions shows it.
        """
        found: list[tuple[list[Formula], list[Assignment]]] = []

        def descend(position: int, guard: list[Formula], assignments: list[Assignment], held: list[Formula], denied: list[Formula]) -> None:
            if position == len(choices):
                found.append((guard, assignments))
                return
            choice = choices[position]
            for condition, assigned in choice.alternatives:
                taken = [*held, *flattened(condition)]
                if not self.excluded(taken, denied):
                    descend(position + 1, [*guard, condition], [*assignments, *assigned], taken, denied)
            refused = [choice.covered] if choice.covered is not None else [condition for condition, _ in choice.alternatives]
            if not self.excluded(held, [*denied, *refused]):
                descend(position + 1, [*guard, *(Not(condition) for condition in refused)], assignments, held, [*denied, *refused])

        descend(0, [], [], [part for condition in conditions for part in flattened(condition)], [])
        return found

    def transitions(
        self, machine: Machine, transition: Transition, environment: dict[str, Leaf], prefix: str
    ) -> list[Transition]:
        """Returns the copies of a clause, one for each combination of the parameters it reads and of its undecided conditional changes."""
        owner = machine.name if transition.source else ""
        formulas = [*transition.conditions, *(change.condition for change in transition.changes if change.condition is not None)]
        paths = [part for update in transition.updates for part in update] + [change.value for change in transition.changes]
        combinations = self.combinations(owner, transition.event, formulas, paths)
        if combinations is None:
            return self.split(machine, transition, environment, prefix)
        noted = len(self.problems)
        copies: list[Transition] = []
        for named, chosen in combinations:
            for copy in self.split(machine, transition, {**environment, **chosen}, prefix):
                conditions = settled(copy.conditions)
                if conditions is not None:
                    copies.append(replace(copy, conditions=[*named, *conditions], variant=len(copies)))
        self.problems[noted:] = list(dict.fromkeys(self.problems[noted:]))
        return copies

    def handlings(self, owner: str, handling: Handling, environment: dict[str, Leaf], subject: tuple[str, ...]) -> list[Handling]:
        combinations = self.combinations(owner, handling.event, handling.conditions, [])
        if combinations is None:
            return [replace(handling, conditions=self.formulas(handling.conditions, environment, handling.line, subject))]
        noted = len(self.problems)
        copies: list[Handling] = []
        for named, chosen in combinations:
            conditions = settled(self.formulas(handling.conditions, {**environment, **chosen}, handling.line, subject))
            if conditions is not None:
                copies.append(replace(handling, conditions=[*named, *conditions], variant=len(copies)))
        self.problems[noted:] = list(dict.fromkeys(self.problems[noted:]))
        return copies

    def split(
        self, machine: Machine, transition: Transition, environment: dict[str, Leaf], prefix: str
    ) -> list[Transition]:
        name = prefix + machine.name
        owner = (name, transition.source, transition.event, transition.target) if transition.source else (transition.event,)
        certain, conditional = self.every(transition, environment, owner)
        conditions = self.formulas(transition.conditions, environment, transition.line, owner)
        plain, copied = self.updates(transition, environment, owner)
        base = replace(
            transition,
            conditions=conditions,
            updates=[*plain, *certain],
            effects=[
                (prefix + counter if counter in machine.counters else counter, operator, amount)
                for counter, operator, amount in transition.effects
            ],
        )
        copies: list[Transition] = []
        for guard, assignments in self.cells(conditions, joined([*copied, *conditional])):
            updates = [*base.updates, *assignments]
            reached = [value for variable, value in updates if variable == name]
            target = reached[0] if transition.stays and reached else base.target
            copies.append(replace(base, conditions=[*conditions, *guard], updates=updates, target=target, variant=len(copies)))
        return copies

    def machine(self, machine: Machine, atom: str, replica: bool) -> Machine:
        prefix = f"{atom}." if atom else ""
        name = prefix + machine.name
        environment: dict[str, Leaf] = {}
        if atom:
            environment[THIS] = Leaf("const", atom, machine.entity)
            # A clause of the machine reads the machine by its bare name as the copy of its instance, as it reads a counter.
            environment[machine.name] = Leaf("var", name, f"{machine.entity}.{machine.name}", tuple(machine.states))
            for counter in machine.counters:
                values = tuple(str(number) for number in range(self.maximum(machine, counter) + 1))
                environment[counter] = Leaf("var", prefix + counter, "counter", values)
        for counter, constant in machine.counter_bounds.items():
            if constant in self.constants:
                self.bounds.append(Premise(machine.line, "", Atom(prefix + counter, "<=", constant)))
            elif not replica:
                self.problems.append(
                    ("UNDEFINED", f"maximum {constant} of counter {counter} is not a constant", machine.line, (name, counter, constant))
                )
        return replace(
            machine,
            name=name,
            replica=replica,
            counters={prefix + counter: self.maximum(machine, counter) for counter in machine.counters},
            counter_bounds={prefix + counter: constant for counter, constant in machine.counter_bounds.items()},
            transitions=[
                copy
                for transition in machine.transitions
                for copy in self.transitions(machine, transition, environment, prefix)
            ],
            shadows=self.shadows(machine, machine.transitions, environment, prefix),
            handlings=[
                copy
                for handling in machine.handlings
                for copy in self.handlings(machine.name, handling, environment, (name, handling.state, handling.event))
            ],
        )

    def shadows(self, machine: Machine, transitions: list[Transition], environment: dict[str, Leaf], prefix: str) -> list[Transition]:
        """Returns the copies of the clauses that take the changes of a reaction, expanded once more without those changes."""
        noted = len(self.problems)
        shadows = [
            copy
            for transition in transitions
            if transition.reacted
            for copy in self.transitions(
                machine, replace(transition, changes=[change for change in transition.changes if not change.line], reacted=()), environment, prefix
            )
        ]
        # The copies with the changes report every problem of the clause already.
        del self.problems[noted:]
        return shadows

    def request(self, request: Request) -> Request:
        stand_in = Machine(request.line, request.name)
        return replace(
            request,
            shadows=self.shadows(stand_in, request.transitions, {}, ""),
            transitions=[copy for transition in request.transitions for copy in self.transitions(stand_in, transition, {}, "")],
            handlings=[copy for handling in request.handlings for copy in self.handlings("", handling, {}, (request.name,))],
        )

    def module_machines(self) -> list[Machine]:
        machines = []
        for machine in self.module.machines:
            if not machine.entity:
                machines.append(self.machine(machine, "", False))
            elif machine.entity in self.atoms:
                atoms = self.atoms[machine.entity]
                machines += [self.machine(machine, atom, atom != atoms[0]) for atom in atoms]
            else:
                reason = "has no scope" if machine.entity in self.entities else "is not defined"
                self.problems.append(
                    (
                        "UNDEFINED",
                        f"entity {machine.entity} of machine {machine.name} {reason}",
                        machine.line,
                        (machine.name, machine.entity),
                    )
                )
                machines.append(self.machine(replace(machine, entity=""), "", False))
        return machines

    def first(self, entity: str) -> dict[str, Leaf]:
        if entity not in self.atoms:
            return {}
        return {THIS: Leaf("const", self.atoms[entity][0], entity)}


class Definitions:
    """Replaces every comparison of a variable that a define binds with the cases of the define."""

    def __init__(self, expander: "Expander", bindings: list[Binding]):
        self.expander = expander
        self.raw: dict[str, tuple[Binding, list[tuple[Formula, str]], list[str]]] = {}
        self.resolved: dict[str, list[tuple[Formula, str]]] = {}
        self.grounded: list[Binding] = []
        for binding in bindings:
            self.ground(binding)
        for variable, (binding, _, _) in self.raw.items():
            cases = self.cases(variable, [])
            if cases is not None:
                self.grounded.append(Binding(binding.line, variable, cases, binding.otherwise))

    def target(self, binding: Binding) -> tuple[list[tuple[str, dict[str, Leaf]]], list[str]]:
        """Returns each variable that a define binds with the environment of its cases, and the values of the variables."""
        expander = self.expander
        entity, _, name = binding.target.rpartition(".")
        if not entity:
            if name not in expander.enums or name in expander.unbound or any(name in machines for machines in expander.bound.values()):
                raise ExpansionError(f"{name} of define is not an enum variable or a field of an entity", name)
            return [(name, {})], list(expander.enums[name].values)
        definition = expander.entities.get(entity)
        fields = dict(definition.fields) if definition is not None else {}
        if definition is None or name not in fields:
            raise ExpansionError(f"{binding.target} of define is not a field of an entity", binding.target)
        if name in definition.fixed or name in definition.starts:
            raise ExpansionError(f"{binding.target} is a fixed or var field, which only the events set", binding.target)
        base = fields[name].removesuffix("?")
        if base not in expander.enums:
            raise ExpansionError(f"{binding.target} holds {fields[name]}, which define cannot name a value of", binding.target)
        values = [*expander.enums[base].values, *([NONE] if fields[name].endswith("?") else [])]
        atoms = expander.atoms.get(entity, [])
        return [(expander.variable(atom, name, binding.line).text, {THIS: Leaf("const", atom, entity)}) for atom in atoms], values

    def ground(self, binding: Binding) -> None:
        expander = self.expander
        owner = ("define", binding.target)
        try:
            variables, values = self.target(binding)
            for value in [*(value for _, value in binding.cases), binding.otherwise]:
                if value not in values:
                    raise ExpansionError(f"{value} is not a value of {binding.target}", binding.target, value)
        except ExpansionError as error:
            expander.problems.append(("UNDEFINED", str(error), binding.line, (*owner, *error.subject)))
            return
        for variable, environment in variables:
            if variable in self.raw:
                continue
            cases = [(expander.formula(formula, environment, binding.line, owner), value) for formula, value in binding.cases]
            self.raw[variable] = (binding, cases, values)

    def cases(self, variable: str, stack: list[str]) -> list[tuple[Formula, str]] | None:
        """Returns the cases of a variable with every define that they read replaced, or None when the defines read each other."""
        if variable in self.resolved:
            return self.resolved[variable]
        binding, cases, _ = self.raw[variable]
        if variable in stack:
            problem = ("UNDEFINED", f"define {binding.target} reads itself", binding.line, ("define", binding.target))
            if problem not in self.expander.problems:
                self.expander.problems.append(problem)
            return None
        replaced = []
        for formula, value in cases:
            result = self.replace(formula, [*stack, variable])
            if result is None:
                return None
            replaced.append((result, value))
        self.resolved[variable] = replaced
        return replaced

    def holds(self, variable: str, value: str, stack: list[str]) -> Formula | None:
        cases = self.cases(variable, stack)
        if cases is None:
            return None
        matching = [formula for formula, named in cases if named == value]
        if self.raw[variable][0].otherwise == value:
            matching.append(conjunction([Not(formula) for formula, _ in cases]) if cases else truth(True))
        return Or(matching) if len(matching) != 1 else matching[0]

    def equal(self, variable: str, other: str, stack: list[str]) -> Formula | None:
        values = self.raw[variable][2]
        if other in values and other not in self.raw:
            return self.holds(variable, other, stack)
        # The other side is a variable too, so the comparison holds when both take one of the values.
        parts = []
        for value in values:
            left = self.holds(variable, value, stack)
            right = self.replace(Atom(other, "=", value), stack)
            if left is None or right is None:
                return None
            parts.append(And([left, right]))
        return Or(parts)

    def replace(self, formula: Formula, stack: list[str] | None = None) -> Formula | None:
        stack = stack or []
        if isinstance(formula, Atom):
            if formula.operator not in ("=", "!=") or (formula.left not in self.raw and formula.right not in self.raw):
                return formula
            if formula.left in self.raw:
                equal = self.equal(formula.left, formula.right, stack)
            else:
                equal = self.equal(formula.right, formula.left, stack)
            return equal if equal is None or formula.operator == "=" else Not(equal)
        if isinstance(formula, InSet):
            if formula.left not in self.raw:
                return formula
            parts = [self.holds(formula.left, value, stack) for value in formula.values]
            return None if any(part is None for part in parts) else Or([part for part in parts if part is not None])
        if isinstance(formula, (Not, Can, Eventually)):
            inner = self.replace(formula.operand, stack)
            return None if inner is None else type(formula)(inner)
        if isinstance(formula, (And, Or)):
            operands = [self.replace(operand, stack) for operand in formula.operands]
            return None if any(part is None for part in operands) else type(formula)([part for part in operands if part is not None])
        if isinstance(formula, Implies):
            premise, conclusion = self.replace(formula.premise, stack), self.replace(formula.conclusion, stack)
            return None if premise is None or conclusion is None else Implies(premise, conclusion)
        if isinstance(formula, (ForAll, Exists, Count)):
            body = self.replace(formula.body, stack)
            return None if body is None else replace(formula, body=body)
        assert_never(formula)

    def formula(self, formula: Formula) -> Formula:
        # A define that reads itself is reported once, and a formula that reads it keeps the variable.
        replaced = self.replace(formula)
        return formula if replaced is None else replaced

    def module(self, module: Module) -> Module:
        if not self.raw:
            return module

        def conditioned(items: list[Transition] | list[Handling]) -> list:
            return [replace(item, conditions=[self.formula(condition) for condition in item.conditions]) for item in items]

        return replace(
            module,
            machines=[
                replace(item, transitions=conditioned(item.transitions), handlings=conditioned(item.handlings), shadows=conditioned(item.shadows))
                for item in module.machines
            ],
            requests=[
                replace(item, transitions=conditioned(item.transitions), handlings=conditioned(item.handlings), shadows=conditioned(item.shadows))
                for item in module.requests
            ],
            refusals=[replace(item, transition=conditioned([item.transition])[0]) for item in module.refusals],
            rules=[replace(item, conditions=[self.formula(condition) for condition in item.conditions]) for item in module.rules],
            invariants=[replace(item, formula=self.formula(item.formula)) for item in module.invariants],
            premises=[replace(item, formula=self.formula(item.formula)) for item in module.premises],
            assertions=[replace(item, formula=self.formula(item.formula)) for item in module.assertions],
            scenarios=[replace(item, given=[self.formula(condition) for condition in item.given]) for item in module.scenarios],
            bindings=self.grounded,
        )


MENTIONS_SKIPPED = frozenset({"enums", "variables", "closures", "mentions"})


def mentions(module: Module) -> Mentions:
    """Collects every text that the statements of a module hold, keeping the values that an `in` lists as one set, and leaving out the value lists of enums."""
    found = Mentions(set(), {})
    stack: list[object] = [module]
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            found.named.add(item)
        elif isinstance(item, InSet):
            for value in item.values:
                found.listed.setdefault(value, set()).add(frozenset(item.values))
            stack.append(item.left)
        elif is_dataclass(item) and not isinstance(item, type):
            stack.extend(getattr(item, entry.name) for entry in fields(item) if entry.name not in MENTIONS_SKIPPED)
        elif isinstance(item, dict):
            stack.extend([*item.keys(), *item.values()])
        elif isinstance(item, (list, tuple, set, frozenset)):
            stack.extend(item)
    return found


def expand(module: Module) -> tuple[Module, list[Problem]]:
    expander = Expander(module)
    templates = {machine.name: machine for machine in module.machines if machine.entity in expander.atoms}
    scenarios = []
    for scenario in module.scenarios:
        template = templates.get(scenario.machine)
        if template is None:
            scenarios.append(replace(scenario, given=expander.formulas(scenario.given, {}, scenario.line, (scenario.name,))))
            continue
        environment = expander.first(template.entity)
        scenarios.append(
            replace(
                scenario,
                machine=f"{environment[THIS].text}.{scenario.machine}",
                given=expander.formulas(scenario.given, environment, scenario.line, (scenario.name,)),
            )
        )
    definitions = Definitions(expander, module.bindings)
    expanded = replace(
        module,
        machines=expander.module_machines(),
        requests=[expander.request(request) for request in module.requests],
        scenarios=scenarios,
        rules=[
            replace(
                rule,
                conditions=expander.formulas(
                    rule.conditions, expander.first(rule.resource), rule.line, (rule.actor, rule.action, rule.resource)
                ),
            )
            for rule in module.rules
        ],
        invariants=[
            replace(item, formula=expander.formula(item.formula, {}, item.line, (item.name,))) for item in module.invariants
        ],
        premises=[
            replace(item, formula=expander.formula(item.formula, {}, item.line, (item.name,))) for item in module.premises
        ]
        + expander.bounds,
        assertions=[
            replace(item, formula=expander.formula(item.formula, {}, item.line, (item.name,))) for item in module.assertions
        ],
    )
    expanded.variables = list(expander.variables.values())
    expanded.mentions = mentions(module)
    expanded.rigid = expander.rigid
    expanded.mutable = expander.mutable
    expanded.choices = [
        chosen_variable(owner, event, parameter.name) for (owner, event), read in expander.choices.items() for parameter, _ in read
    ]
    expanded = apply_events(expanded, expander.problems)
    return definitions.module(expanded), expander.problems
