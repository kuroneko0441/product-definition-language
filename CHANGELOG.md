# Changelog

This file records the notable changes of each release of the product definition language (PDL) compiler. Each release is tagged `v<version>` in the Git repository.

## 0.17.0 - 2026-12-20

This release adds the following feature:

- `pdl scenarios <paths> --output <file>` writes the scenarios of every module as one JSON snapshot, and `--check <file>` names each module and scenario that differs from the product definition and fails when one does. An app commits the snapshot and replays each scenario against its requests, so its tests need neither the product definition nor the compiler. The snapshot leaves out lines, run names, and sentences, so an edit to comments or labels keeps it, and two modules of one name are `INCONSISTENT`.

This release changes the following behavior:

- The refusing scenarios include the events that a final state refuses, so an app replays the refusals that a final state guarantees.

This release fixes the following problem:

- A scenario takes the same path wherever the module declares its statements. Moving the declaration of an event picked a different path of the same length before, so the scenarios changed although the module did not.

## 0.16.0 - 2026-12-16

This release changes the following behavior:

- When a group of imported machines has too many states to enumerate, the second grouping splits it into a lower part, whose events read no other machine of the group, and one unit for each instance of the rest. An event that changes several instances counts as a joint step of their units. A module that imports trading parties that read the memberships of a deeper file, such as a module with two trading parties and an event that ends every picked one, no longer needs a `scope` of 1 for the memberships to avoid `TOO_LARGE`.
- A reaction declared in an imported file keeps the event that it answers apart in the grouping of imported states, as a reaction of the module does. A module that imports a module with a reaction no longer reports `TOO_LARGE` when that module alone stays within the limit.
- The Korean document names a field that a change sets through an event input or a quantified variable by its labels, such as `고른 거래 조회의 거래 가능 여부 = 보유중` instead of `l.badge = Held`, and the value of the change by its label.
- The Korean document and narrative write `none` as `없음`, and a condition reads `x = none` as `x가 없을 때`.
- A computed value names an imported machine of its sources by its label when no rule of the module reads the machine, and the draft names an unknown of a finding by its label.

This release fixes the following problem:

- When the states pass the limit, an imported state that the grouping stands for with another state no longer loses an imported event that a reaction answers, so a module with a reaction reaches the states that the reaction leads to. A `reachable` property of such a module failed before when the state from which the event happens was not read by the module.

## 0.15.0 - 2026-12-16

This release adds the following features:

- `on <Machine>.<Event> { <guard> => <changes> … }` and `on <Event> { … }` add changes of the module to every step in which an imported event takes a clause with changes. The guard reads the state before the step, `this` names the instance of the imported event, and the changes set the machines and `var` fields of the module. Changes of one step that set one variable to different values are a `CONTRADICTION`.
- A clause applies an imported event without a machine by naming it among its changes, such as `Mode' = Manual & ClearEndNotices`. The step takes the changes of the clause of the event that holds, the event happens only in the steps of the clauses that apply it, and a case in which the event refuses while the guard of the clause holds is a `CONTRADICTION`.

This release changes the following behavior:

- The file that declares an imported event checks it without the reactions and the clauses that apply it, and the module with the reaction or the applied event checks the combined steps. A module that imports that module takes the same steps.
- When the checks count imported states once for each group, an imported event that a reaction answers keeps the groups apart only by the conditions that the reactions add, so a module that answers events of a deeply imported file stays within the limit.
- The permission section of the generated document shows the label of each permission without its identifier.

## 0.14.0 - 2026-12-16

This release changes the following behavior:

- When the states that the checks count pass the limit, the checks count once the imported states that give every comparison of the module the same result and reach the same such states through imported events that change none of these results. A module that imports a machine gated by imported switches, such as menus that an imported event turns on and off, no longer reports `TOO_LARGE`. Imported states that can repeat such events forever stay apart from those that cannot, so an `eventually` keeps its result.
- A path of a finding or a scenario includes the imported events that a counted state takes first, so every event of the path can happen in order.
- The checks start from one combination of each set of fixed values that swapping values relates, when no statement names those values alone and they belong to the same enums and the same listed sets of `in`. A module that compares the kind of a link with the kind of a menu in a scope of one menu no longer needs an assumption that fixes the kind.

This release fixes the following problem:

- A `define` whose cases read an imported machine of an entity that no other statement of the module reads no longer reports `UNDEFINED`, and a module that imports such a define without reading its variable leaves the define to its file.

## 0.13.0 - 2026-12-16

This release adds the following feature:

- `define <Entity>.<field> { <formula> => <Value> … else <Value> }` and `define <Enum> { … }` tie a field without a mark or an enum variable to the state in every step. A module that imports the field of another file binds it to its own machines this way, and the guards of the imported machines read the bound value. Cases that give different values and can hold together are a `CONTRADICTION`.

This release changes the following behavior:

- The checks of a module include an imported machine or an imported event without a machine that changes a `var` field which the module or an included imported machine reads.
- The checks count once the imported states that give the module the same values and lead to states that it cannot tell apart, so a module that reads one imported machine no longer pays for every machine that the guards of that machine read.
- The checks enumerate the fixed values that the assumptions over them allow, so a scope whose fixed values have too many combinations no longer passes the limit when the assumptions narrow them.
- A step checks only the assumptions that read a value it changes, and the starts share the combinations of the values that the assumptions leave open, which give the same results in less time.
- A module that declares no machine, event, assumption, invariant, or property no longer enumerates the states of the machines that it imports.
- `pdl diff` compares the reachable states of the machines that a module declares and leaves the imported machines to their files.

This release fixes the following problem:

- A comparison of a field with a value that shares its name with a machine or an enum variable, such as `this.hold_payment = Unpaid` next to a machine `Unpaid`, reads the value instead of reporting `UNIT_MISMATCH` or `UNDEFINED`.

## 0.12.1 - 2026-12-16

This release fixes the following problem:

- A module that imports the file declaring an entity and receives a slice of that entity through an import of an import now joins the slice, so a `derive` source or a guard reads the fields of the slice instead of reporting `UNDEFINED`.

## 0.12.0 - 2026-12-16

This release adds the following features:

- `import` merges the computed values of another file, so a `derive` of the importing module names an imported computed value as its source. The file that declares the computed value reports its findings.
- `import` merges the `permit` and `forbid` rules of another file. A combination of actor, action, and entity that an imported file checks with the same rules belongs to that file, and the importing module checks every other combination with all the rules that match it.
- A computed value names an enum as its source without a link, like a machine that belongs to no entity.

This release changes the following behavior:

- The generated document of a module lists only its own rules and computed values, and its permission summary leaves out the combinations that an imported file checks.

## 0.11.0 - 2026-12-16

This release adds the following feature:

- A module adds fields to an entity of a file that it imports by declaring the entity again with the same key, and two imported files that each declare a slice of one entity give the module one entity. Slices whose keys, shared field types, or `fixed` and `var` marks differ are reported as `DUPLICATE` with the difference.

This release changes the following behavior:

- A guard that reads its own machine by name or as `this.<Machine>`, also inside parentheses or a `pred`, reads the state that the clause leaves.
- The checks of a module leave out an imported machine that only a computed value names as a source.
- A clause whose enum combinations pass the enumeration limit keeps its guard, because the solver finds an enabling combination for each configuration. A `TOO_LARGE` finding about such a clause now means that the solver could not decide its combinations.
- The checks of the combined machine states run many times faster, so modules that took minutes take seconds.

This release fixes the following problems:

- An imported file reads what it imports whatever order the importing module lists its imports in, so a label of an imported field no longer fails as undefined.
- A guard of a machine of an entity that names the machine inside parentheses is no longer `UNDEFINED`.
- A `pred` that reads the machine of its own clause through `this` no longer gives a `CONTRADICTION` with a state that the clause does not leave.
- A clause with too many enum combinations no longer reaches states that its guard forbids, which reported invariant violations that cannot happen.
- A `DUPLICATE` of an imported definition is reported at the line of the importing module, so the message names the lines of the right files.

## 0.10.0 - 2026-12-14

This release adds the following feature:

- `source` in the `text` block also names where an `inv`, an `assume`, a `prop`, or a `law` comes from.

This release changes the following behavior:

- The language is the product definition language, and the package is `product-definition-language`. Messages and documents call the modules and design files of one directory a product definition, and the English document labels its level as the definition level.

This release fixes the following problems:

- A `RACE` note says that an order changes nothing instead of ending with any condition.
- A `RACE` note applies the second event when its clause reads fewer values than the clause of the first order, instead of reporting it as refused.

## 0.9.0 - 2026-12-14

This release adds the following features:

- A finding with a counterexample retells it as a sentence in the labels of the `text` block, with the actor, the parameter values, and the free values of each step. The text output and a draft show it under the finding, and JSON output gives it as `narrative` and the steps of the witness as `steps`.
- `source` in the `text` block names where a rule, a clause, an `else` clause, an event of a machine, or an event without a machine comes from, and the generated document shows it under the item.
- `RACE` notes two events of different actors that one reachable state accepts when the two orders of processing them end differently, and the generated document lists each race with both orders under concurrent requests.
- `pdl scenarios` writes event sequences that apply every clause in every reached source state and show each refusal of a machine once, each with a sentence and, where a run can express it, a run.
- `pdl diff` compares two versions of a plan, or the plan with a git revision through `--base`, and reports the changed definitions, findings, levels, reachable states, outcomes, and incompatible stored texts.
- `pdl stored` writes the stored texts of a plan as a JSON snapshot with `--output` and compares a snapshot with the plan with `--check`.

This release changes the following behavior:

- `build`, `check`, and the generated document report `RACE` notes, which bound no level.
- The witness in JSON output has `steps` and `orders`, and each finding has `narrative`.

## 0.8.0 - 2026-12-13

This release adds the following features:

- `count(x in S: f)` compares the number of values or instances for which `f` holds with a number, a constant, or a counter, so a guard keeps a limit on how many instances hold a state at once and an invariant checks it.
- `import` carries `pred` and `fun` definitions into the importing file and every file that imports it.
- A change copies the value of another field into a `var` field, as in `this.kept' = this.mark`, and `all x in <Entity>, y in <Entity>: <formula> => <change>` binds several instances in one change.
- Two states of a machine can share a stored text.

This release changes the following behavior:

- A definition named `count` is a syntax error.
- A definition that the importing module declares under the name of an imported `pred` or `fun` is reported as `DUPLICATE`.
- A constant that only the bounds of counts read is checked up to one past the largest number that those counts reach, and a finding names that value for every larger one.
- A state whose reachability the solver does not decide within its time limit is reported as `TOO_LARGE`.

This release fixes the following problem:

- A reachability query that reaches the solver time limit no longer stops the compiler with a z3 `canceled` exception.

## 0.7.0 - 2026-11-26

This release adds the following features:

- An `event <Name>` statement declares an event that no machine owns, such as a request that changes nothing or a change of every instance that matches a condition. A screen triggers it by its name, and a run of several machines lists it by its name.
- `accept` as the outcome of a clause declares that the event succeeds and changes nothing.
- A clause changes several machines and instances in one step. It sets another machine of the module, the machine of a named instance, or, with `all x in <Entity>: <condition> => <change>`, every instance for which the condition holds.
- An event takes parameters, written as `<Machine>.<Event>(c in Cause?)`, and a clause stores a parameter in a `var` field. A run gives the values, as in `RecordCause(Blur)`.
- `time` is a reserved actor for a transition that happens as time passes with no actor behind it. A clause that `time` causes without an `after` text is reported as `MISSING`.
- `import` merges the machines, events without a machine, constants, scopes, and `assume` statements of the imported file. A module reads an imported machine in its guards and invariants, cannot change it, and reports no finding about it.
- A `text` entry gives `why` to an event, an actor, an external system, an action, or a permission, `stored` to a state of a machine, and `why` to the `else` clause of a machine declaration through `<Machine>.else`.
- The type of a computed value is an entity or takes `?`, and a source of a computed value is a machine.
- The reference shows how an entity of a pair holds a state or a computed value for each pair.

This release changes the following behavior:

- A definition named `time` is a syntax error.
- A statement that starts with `event` declares an event without a machine.
- A state that only another event sets is reachable, so it is no longer reported as `UNREACHABLE`.
- A run applies a guarded `reject` clause before the `else` clause of the event, so a run through a refused case fails even when the `else` clause ignores the event.
- An event block for a machine that the module imports is a syntax error.
- `pdl consistency` compares the stored texts of the states and the parameters of the events of a machine.

## 0.6.0 - 2026-11-12

This release adds the following features:

- A design file, which starts with `design <name>`, lists the screens of a plan. Each screen names the actors or permissions that open it, the items it shows, and the events it triggers, and each name is checked against every module in the directory of the file.
- A `text` entry of a design file takes a `note` on a screen or on one link of a screen.
- `pdl build` writes a document from a design file, which lists the links of each screen with the module that defines each one.
- `pdl consistency` reads the design files of a plan. It reports `INCONSISTENT` for a screen that two design files define or that shares its name with a definition of a module, and `UNTRIGGERED` for an event that a permission causes and no screen triggers.
- The reference states which layer a rule belongs to: a rule that still holds when a screen is replaced belongs in a module.

This release changes the following behavior:

- `pdl consistency` reports `UNREFERENCED` instead of `pdl build` and `pdl check`, and counts the uses in every module and design file of the plan.
- An unverified unknown that nothing assumes is reported as `UNVERIFIED` without the remark that nothing assumes it.
- A screen inside a module is reported as `DEPRECATED`, and a later release refuses it.

## 0.5.1 - 2026-10-21

This release changes the following behavior:

- The generated document follows the level name with what the level guarantees, and the `logical` level reads 설계 검토 가능 in Korean and ready for design review in English.

## 0.5.0 - 2026-10-21

This release adds the following features:

- A module reaches one of the levels `poc`, `logical`, `usable`, and `confirmed`, and the generated document states it. `--require <level>` of `build` and `check` sets the level that a module must reach, and each finding in JSON has the `level` it bounds.
- A machine declaration takes `else reject` or `else ignore`, which applies to every event of the machine that has no `else` clause of its own.
- A `text` entry can label a definition that the module imports.
- `pdl consistency` reports `REDECLARED` when two files declare one unknown instead of sharing it through `import`, and compares constant ranges, `fixed` fields, and the permissions that an actor grants.
- A quantifier ranges over a machine, a counter, or a constant, and a guard names its source states with `|`, `&`, and `!`.

This release changes the following behavior:

- A final state rejects every event that no clause of it names, so it is no longer reported as `UNHANDLED`.
- An unverified unknown that nothing assumes is reported as one `UNVERIFIED` note instead of `UNREFERENCED` and `UNVERIFIED`.
- An unknown with `open yes` is listed under open items in the generated document instead of the assumptions.
- `@` after a `reject` or `ignore` clause, an attribute given twice in a `text` entry, a rule tag named like a definition, an enum without values, and a scope of 0 are syntax errors.

This release fixes the following problems:

- An invariant or an assumption without a free enum, such as `all v in S: v = On`, is checked.
- A guard such as `B = R | B = K` no longer adds a transition from every state.
- A value outside the enum in the body of `some` is reported as `UNDEFINED`.
- A run through an undefined event of one machine is reported as `UNDEFINED`.
- An omitted `verified` or `open` flag agrees with `no` in `pdl consistency`.
- A number in non-ASCII digits and an imported file that is not UTF-8 text are syntax errors instead of tracebacks.

## 0.4.0 - 2026-10-19

This release adds the following features:

- A `permission` statement declares what an account may do, and `actor <Name> grants <permissions>` lists the permissions that a role holds.
- The `@` list of an event, a clause, or a screen accepts a permission, which stands for any account that holds it. The generated document lists each permission with the events and screens that require it and the actors that grant it.
- `import` merges the unknowns of the imported file, so modules share one question. An importing module reports an imported unknown only when it assumes it, at the line of the declaring file.
- `pdl consistency` compares unknowns and permissions of the same name across modules.
- `assume`, `inv`, `prop`, and `fair` statements take `assuming <unknowns>`.

This release changes the following behavior:

- An unknown shares the names of the module, so an unknown named like an enum, a machine, or another definition is reported as `DUPLICATE`.
- An unknown policy other than `value` or `structure` is a syntax error instead of an `UNDEFINED` finding.
- `UNREFERENCED` also reports a permission that no event, clause, or screen requires.

This release fixes the following problems:

- An unknown that only an invariant, a premise, a property, or a fair event depends on is no longer reported as unreferenced.
- An undeclared name in the `assuming` list of a law, a screen, or a computed value is reported as `UNDEFINED`.
- An unknown attribute with a misspelled key, a repeated key, or a `verified` or `open` value other than `yes` or `no` is a syntax error instead of being ignored.

## 0.3.0 - 2026-10-19

This release adds the following features:

- Each finding has a `key` that stays the same when its wording or line changes, the `subject` names it concerns, and a `witness` with its counterexample.
- `pdl check` prints the findings without writing documents, and `--format json` prints them as JSON.
- `pdl build` takes a directory and builds every module in it.
- `pdl --version` prints the version.

This release changes the following behavior:

- A syntax error is returned as a `SYNTAX` finding, and an unreadable module is reported without a traceback.
- A problem in an imported file is reported at that file and its line.
- A `text` entry that gives a name a label or a rationale that the name cannot hold is a syntax error.
- A solver query that ends undecided is reported as `TOO_LARGE` instead of passing.

This release removes the following feature:

- The earlier keyword syntax is no longer read. `pdl convert` from `v0.2.1` rewrites a module in that syntax.

This release fixes the following problem:

- An inequality through a missing reference is false, as the reference states.

## 0.2.1 - 2026-10-15

This release adds the following feature:

- The language reference ships with the compiler, and `pdl reference` prints the reference of the running release.

## 0.2.0 - 2026-10-14

This release adds the following features:

- A plan is written as sets, transition relations, and formulas, and one `text` block holds every label and rationale.
- A machine can run once for each instance of an entity, and a formula reads fields through references.
- `assume` and `prop` state assumptions and properties as full formulas, and `eventually` with `fair` requires that a state is reached.
- `const` declares an undecided number, and the checker verifies the plan for every value in its range.
- The Z3 solver runs the checks that are too large to enumerate.
- A computed value declares its type and inputs, and a clause sets a `var` field.
- `pred` and `fun` name a condition or a path once for reuse.

## 0.1.0 - 2026-10-11

This first release provides the following features:

- Enums, entities, terms, actors, actions, and permit and forbid rules, with a check that every combination of actor, action, and entity is covered.
- State machines with guards, cyclic flows, counters, and time limits, with checks for unreachable states, traps, and unhandled events.
- Invariants with quantifiers, scenarios that replay events across machines, derived statuses, and screens.
- Unknowns with sources and provisional decisions, and draft builds for modules with holes.
- Imports of shared files, stored database texts for enum values, and `pdl consistency` for the modules of one plan.
- Markdown documents generated from hole-free modules.
