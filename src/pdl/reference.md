# PDL language reference

This reference describes the product definition language (PDL) that this release of the compiler accepts. `pdl reference` prints it, so a writer, human or agent, reads the syntax of the compiler it runs.

## Module files

A module is a file with the `.pdl` extension that starts with `module <name>`, followed by statements in any order. A file that starts with `design <name>` is a design file, which the section on design files describes. The statements hold only identifiers and formulas, and one `text` block holds every display text and rationale. Identifiers are written in English, and the `text` block gives the display text that the generated document uses. A `#` starts a comment.

A logic statement never carries a label or a rationale, so an edit to wording never touches a logic line.

## Formulas

Every condition is a formula over enum variables, counters, constants, and machine states. The operators are:

| Operator | Meaning | Accepted symbol |
|---|---|---|
| `&` | and | `∧` |
| `\|` | or | `∨` |
| `!` | not | `¬` |
| `=>` | implies | `⇒` |
| `=`, `!=` | equal, not equal | `≠` |
| `<`, `<=`, `>`, `>=` | order of numbers | `≤`, `≥` |
| `x in {A, B}` | membership | `∈` |
| `all v in S: f` | for every value or instance | `∀` |
| `some v in S: f` | for some value or instance | `∃` |
| `count(v in S: f) < n` | number of values or instances for which `f` holds | |

The ASCII spelling is the canonical one, and the Unicode symbols are aliases. A name in a comparison that is both a value of the other side and a machine or an enum variable, such as `this.hold_payment = Unpaid` next to a machine `Unpaid`, is read as the value, because the machine holds values of another type. A quantifier ranges over an enum, a scoped entity, a machine, a counter, or a constant. A number is written in ASCII digits. A quantifier extends as far to the right as it can, so a quantifier inside a larger formula takes parentheses.

A count ranges over the sets that a quantifier ranges over. Its body reads what a quantifier body reads, including `this` and the parameters of an event. A comparison sets a count against a number, a constant, or a counter on either side with `=`, `!=`, `<`, `<=`, `>`, or `>=`. A comparison of two counts is a syntax error, and a definition named `count` is one too. When only the bounds of counts read a constant, the checker checks the constant up to one past the largest number that those counts reach, because every larger value gives each comparison the same truth. A finding then names that value for every larger value, so a limit of 1,000 over a scope of 2 is checked as 3. In the following module a worker claims at most `slots` analyses at once. `Rush` lets a debugger start an analysis past the limit, so the checker reports that `within_slots` fails:

```
Analysis.Claim @Worker {
    Analysis = Queued & count(j in Job: j.Analysis = Running) < slots => Analysis' = Running
    else ignore
}
Analysis.Rush @Debugger {
    Analysis = Queued => Analysis' = Running
    else reject
}
inv within_slots: count(j in Job: j.Analysis = Running) <= slots
```

## Sets and variables

The declarations look like this:

```
import "common.pdl"
term Dealer
Status : {Active, Closed}
Order key (id) passive {
    id: Text
    placed_on: Day
    closed_on: Day?
    items: list Item
    dealer: Dealer fixed
}
scope Order 2
const limit : 1..5 assuming limit_decided
```

The declarations mean:

- `import` merges the enums, entities, terms, declarations, unknowns, constants, scopes, machines, events without a machine, named conditions and paths, computed values, `permit` and `forbid` rules, `define` statements, and `assume` statements of another file, resolved relative to the importing file. A cycle, a missing file, or a file that is not readable UTF-8 text is a syntax error. Each file sees everything that it imports, whatever order the importing module lists its imports in.
- An entity that the importing module and an imported file, or two imported files, each declare is one entity with the fields of every slice. The slices take the same `key`, or one of them takes none, and a field that two slices list has the same type and the same `fixed` or `var init` mark. The importing module adds its own fields and machines to an entity of a shared file this way, and its slice decides whether the entity is passive. Slices that disagree stay apart and are reported as `DUPLICATE` with the difference, and so is an entity that one file declares twice.
- `term` names a concept that the product definition uses without modeling it.
- `<Name> : {…}` declares an enum, which is a closed set of at least one value and a variable that holds one of them.
- `<Name> { … }` declares an entity with typed fields, an optional `key`, and a `passive` flag. The flag takes the entity out of the permission rules, so the coverage check does not require a rule for it.
- A field type is a built-in type (`Text`, `Int`, `Bool`, `Timestamp`, `Decimal`, `Money`, `Duration`, `Day`, `Week`, `Month`), an enum, or an entity, with `?` for optional and `list` for several.
- `scope <Entity> <n>` creates exactly `n` instances named `<Entity>1` to `<Entity>n`, and `n` is at least 1 and at most 6.
- `const <name> : <low>..<high>` declares a number that the product definition has not fixed. The checker verifies the product definition for every value in the range, and `assuming` ties the constant to the unknown that it stands for.

An imported machine keeps the states, events, clauses, counters, and display text that its file gives it, and the importing module reads it like its own machine:

- An imported machine is read-only. An event block or a counter declaration for it in the importing module is a syntax error, and a clause that sets it is `UNDEFINED`, while a run may replay its events and a `fair` statement may name one. A step changes the machines of two files together only through a reaction or an applied event, which the section on steps across files describes.
- The checks of a module include an imported machine when a formula, a run, or a `fair` statement of the module names the machine or one of its counters, or when the guard of another included imported machine or an included imported `assume` reads it. They include an imported machine or an imported event without a machine whose clause changes an included imported machine or a `var` field that the module or an included imported machine reads, because it changes what the module reads, and an imported event without a machine that a run names. They also include the imported constants that these read. The checks leave out every other imported machine, event, and constant, including a machine that only a computed value names as a source.
- An included imported machine constrains the reachable states, so an invariant, a property, an unreachable state, or a trap of the importing module is checked against what the imported machine does. The findings about the imported machine itself, such as an unhandled event, an unreachable state, or an overflow of its counter, belong to the module that declares it.
- The checks count once the imported states that give the module the same values and step into states that it cannot tell apart either, so an imported machine that only a guard of another imported machine reads adds only the states that change what the module reads. A finding shows the values that the module does not read from one of the imported states that it stands for. An imported machine whose guard reads a define of the module keeps every state, and so does every imported machine of a module whose `fair` statement names an imported machine.
- When the states that the checks count this way pass the limit, the checks count again with four more groupings:
  - Imported states that give every comparison of the module the same result, and that reach the same such states through imported events that change none of these results, count once. Imported states that can repeat such events forever stay apart from those that cannot, so an `eventually` keeps its result. An imported state from which such events lead to an imported event that a reaction answers takes the reaction too.
  - Imported machines with too many states together are grouped in parts. The lower part holds the machines whose events read no other machine of the group, such as the memberships that the trading parties read, and each instance of the rest, such as each trading party, is grouped apart under every result of the comparisons that it reads of the lower part. An event that changes several instances, such as an event that ends every picked trading party, takes effect only when the conditions of every instance hold, so each instance is grouped by the conditions that read it alone. The groups of the parts then combine.
  - A path of a finding or a scenario includes the imported events that a counted state takes first, so every event of the path can happen in order.
  - Fixed values that no statement names alone, and that belong to the same enums and the same listed sets of `in`, stand for each other, so the checks start from one combination of each set of combinations that swapping them relates. A finding then shows the combination that the checks started from.
- The `assume` statements of an imported file apply to the checks of the importing module once they include a machine of that file, and their own findings belong to that file. When the assumptions of several imported files cannot hold together, the importing module reports a `CONTRADICTION` at its first `import` and checks without the imported assumptions. The invariants and properties of the imported file stay with that file.
- The `scope` of the importing module replaces an imported `scope` of the same entity.

## Machines and transition relations

A machine is a variable with an initial value. Each event is a set of clauses that relate the current state to the next state:

```
Booking : {Requested, Confirmed, Cancelled} init Requested final {Confirmed, Cancelled}
Account : {Active, Locked} init Active cyclic
Account.Tries : 0..limit

Booking.Confirm @Staff {
    Booking = Requested & Payment = Paid => Booking' = Confirmed
    else reject
}
Booking.Cancel {
    Booking in {Requested, Confirmed} => Booking' = Cancelled @Customer, Staff
    else reject
}
Account.Fail @Member {
    Account = Active & Tries < limit => Tries' = Tries + 1
    Account = Active & Tries = limit => Account' = Locked as lock
    else reject
}
```

The parts mean:

- `init` names the initial state, and `final` lists the states where the machine ends. `cyclic` marks a machine that returns to its initial state instead of ending. A final state rejects every event that no clause of it names.
- `else reject` or `else ignore` at the end of the declaration, with an optional `assuming` list, is the `else` clause of every event of the machine that has no `else` clause of its own.
- `<Machine>.<Counter> : 0..<max>` declares a counter of the machine, which starts at 0. The maximum is a number or a constant, and the machine is declared before its counters. A formula reads a counter by its name alone, so two machines of one module cannot share a counter name.
- `<Machine>.<Event> @<actors> { … }` declares an event and the actors or permissions that cause it. An event declared this way belongs to one machine, and a clause of it may also set other machines of the module. The section on events without a machine describes an event that no machine owns.
- A clause is `<guard> => <outcome>`. The conjuncts of the guard that compare only the machine itself, with `=`, `!=`, `in`, and any combination of them under `|`, `&`, and `!`, name the states that the clause leaves, and a clause without such a conjunct leaves every state.
- Any other part of the guard that reads the machine itself, by its name or as `this.<Machine>` and also inside parentheses or a `pred`, reads the state that the clause leaves. `(Request = Requested | Flag = On) => …` leaves `Requested` under any `Flag` and every other state when `Flag = On`.
- A guard that starts with a quantifier takes parentheses, because the quantifier extends past the `=>` of the clause otherwise.
- The outcome is a list of changes joined with `&`, or `reject`, `ignore`, or `accept`.
- `<Machine>' = <State>` in the outcome names the next state, and a clause without it stays in its state unless another change of the clause sets the copy of the machine that the clause belongs to.
- `<Counter>' = <n>` sets a counter, and `<Counter>' = <Counter> + <n>` raises it. A clause sets only the counters of its own machine.
- `this.<field>' = <Value>` sets a `var` field of the instance, and `<Instance>.<field>' = <Value>` sets a `var` field of a named instance.
- `<Other>' = <State>` sets another machine of the module that belongs to no entity.
- `this.<Machine>' = <State>` and `<Instance>.<Machine>' = <State>` set the copy of a machine of an entity that belongs to the instance or to a named instance, such as `Order2`. Inside an event of the machine itself, `this.<Machine>' = <State>` means the same as `<Machine>' = <State>`.
- `all x in <Entity>: x.<Machine>' = <State>` and `all x in <Entity>: x.<field>' = <Value>` apply one change to every instance of a scoped entity, and `all x in <Entity>: <formula> => x.<Machine>' = <State>` applies it to every instance for which the formula holds. The formula may name `x`, `this`, and anything that a guard reads. `∀` is an alias of `all`, and `some` cannot start a change.
- A change for every instance holds a single change and extends as far to the right as it can, like a quantifier in a formula, so it takes parentheses when another change follows it, and a quantifier inside its condition takes parentheses too.
- The changes of a clause happen in one step, and the guard and every condition of a change read the state before the step.
- Two changes of one clause that set one variable to different values are a `CONTRADICTION`, which includes a change for every instance that reaches `this` while the clause sets its own machine to another state. When the overlap depends on a condition, the checker reports it only if some case satisfies the guard and the conditions together. Setting one variable twice to the same value is allowed.
- A change that sets another machine counts for that machine as a transition from each state that the guard and the condition of the change allow, so a state that only another event sets is reachable.
- `reject` and `ignore` as the outcome declare that the event changes nothing. `else reject` or `else ignore` covers every case that no other clause names.
- `accept` as the outcome declares that the event succeeds and the machine stays in its state, so the clause needs an actor like a clause with changes. `else accept` covers every case that no other clause names in the same way.
- `@<actors>` after a clause replaces the actors of the event for that clause. A `reject` or `ignore` clause changes nothing and refuses or drops the event, so it names no actors.
- `assuming <unknowns>` after a clause names the unknowns that it depends on, and the generated sentence marks the assumption.
- `as <tag>` after a clause names it, so that the `text` block can attach a rationale or a time limit to it.
- `time` is a reserved actor that needs no declaration. It stands for a transition that happens as time passes with no actor behind it, such as a request that counts as failed when no result arrives in time. Its clause carries a tag and an `after` in the `text` block. `time` cannot open a screen, and nothing else can be named `time`.

```
Recognition.Expire @time { Recognition = Requested => Recognition' = Failed as expire }
text { Recognition.Expire.expire after "요청 후 10분" }
```

The following machine keeps at most one replay run marked as the baseline, because marking one run unmarks every other run in the same step:

```
Run key (id) passive { id: Text }
scope Run 3
Baseline of Run : {No, Yes} init No cyclic
Baseline.Set @Operator {
    Baseline = No => (all r in Run: r != this => r.Baseline' = No) & Baseline' = Yes
    else reject
}
Baseline.Clear @Operator {
    Baseline = Yes => Baseline' = No
    else reject
}
inv one_baseline: all a in Run: all b in Run: a.Baseline = Yes & b.Baseline = Yes => a = b
```

An event takes parameters, which are values that its actor chooses. The worker records one of three causes or none on a photo:

```
Cause : {Blur, Glare, Crop}
OcrReportPhoto key (id) passive {
    id: Text
    cause: Cause? var init none
}
scope OcrReportPhoto 1
Report of OcrReportPhoto : {Open, Closed} init Open final {Closed}
Report.RecordCause(c in Cause?) @EditGroundTruth {
    Report = Open => this.cause' = c
    else reject
}
```

The parameters follow these rules:

- `<Machine>.<Event>(<p> in <Set>, <q> in <Set>) @<actors> { … }` declares the parameters of an event. A parameter ranges over an enum or over the instances of a scoped entity, and `?` after an enum adds the value `none`. Any other range is `UNDEFINED`.
- A parameter holds only inside its event. A name that repeats in the list, the name `this`, a name of a definition of the module, a value of an enum, a state of a machine, and a name that a quantifier of the event binds again are syntax errors.
- A guard reads a parameter as a value, as in `c = Blur`, `c in {Blur, Glare}`, `c != none`, and `this.cause = c`. A path through a parameter that names an instance, such as `p.cause` or `p.Report`, reads that instance.
- A change sets a `var` field to a parameter, as in `this.cause' = c`, `<Instance>.<field>' = c`, and `all x in <Entity>: x.<field>' = c`. Every value of the parameter is a value of the field, so both hold the same enum and the parameter takes `?` only when the field does, and a value that does not fit is `UNDEFINED`. A change through a parameter that names an instance, such as `p.cause' = c` or `p.Report' = Closed`, sets that instance. A clause cannot set a machine to a parameter.
- An event with parameters stands for one event for each combination of their values. The checker copies each clause once for each combination of the parameters that the clause reads, drops a copy whose guard cannot hold, and counts the copies as one clause.
- The clauses cover every case and agree for each combination of values, and `else` covers the remaining cases for every value. A finding about coverage names the values, such as `Report.RecordCause.c=none`.

A change copies the value that another field holds. A row keeps its own mark when it is added, and `Share` gives every draft row the mark of a row that is already added:

```
Mark : {Plain, Starred}
Row key (id) passive {
    id: Text
    mark: Mark fixed
    kept: Mark? var init none
    shared: Mark? var init none
}
scope Row 2
Line of Row : {Draft, Added} init Draft final {Added}
Line.Add @Editor {
    Line = Draft => Line' = Added & this.kept' = this.mark
    else reject
}
event Share @Editor {
    => all r in Row, s in Row: r != s & r.Line = Draft & s.Line = Added => r.shared' = s.kept
}
```

A copy follows these rules:

- `this.<field>' = <path>` and `<Instance>.<field>' = <path>` copy the value of the field that the path reads into a `var` field. The path starts with `this`, a named instance, a parameter that names an instance, or a variable of the change, and it reads a field as a path in a guard does.
- `all x in <Entity>, y in <Entity>: <formula> => x.<field>' = y.<field>` binds several instances and applies the change to each combination of them for which the formula holds. The change sets a machine or a field of the first variable, and the formula and the copied path read every variable.
- A copy reads the field before the step, so two fields that one clause copies into each other trade their values.
- The copied field and the field that the change sets hold the same enum or entity. Every value of the copied field is a value of the field that the change sets, so a copy of a field with `?` into a field without it is `UNDEFINED`.
- A copy through a reference that is `none` changes nothing.
- A clause copies a field into a `var` field. A copy into a machine or a counter is a syntax error or `UNDEFINED`, and a copy of the state of a machine or of a counter is `UNDEFINED`.
- The checker copies a clause once for each value that the copied field can hold, as it does for a parameter, and counts the copies as one clause.
- Two instances that give one field different values in one step are a `CONTRADICTION`, like two changes that set one variable to different values. The formula of the change therefore allows one source for each instance, as `r != s` does in a scope of two instances.

## Instances and paths

A machine of an entity runs once for each instance, and a formula reads the fields of an instance through a path:

```
Flow of Order : {Draft, Paid} init Draft final {Paid}
Flow.Pay @Gateway {
    Flow = Draft & this.dealer.grade = Gold => Flow' = Paid
    else reject
}
prop gold_only: always all o in Order: o.Flow = Paid => o.dealer.grade = Gold
```

The parts mean:

- A field whose type is an enum or a scoped entity is a function from an instance to one value, and `?` adds the value `none`.
- A field marked `fixed` keeps its value for the whole run.
- A field marked `var init <Value>` starts at the given value and changes only when a clause sets it. The initial value is required, as it is for a machine.
- A field with neither mark changes between transitions like an enum variable.
- A clause sets a `var` field to a literal value, to a parameter of the event, or to the value that another field holds. It cannot set a field that it reaches through a reference.
- A path such as `o.dealer.grade` reads a field through a reference, and a comparison through a `none` reference is false.
- `o.<Machine>` and `o.<Counter>` read the state and the counters of the copy that belongs to the instance `o`.
- `this` names the instance of the copy inside its clauses, the entity of a `permit` or `forbid` rule inside its condition, and the first instance in a run of the machine.
- A formula cannot read a field of a basic type or a `list` field.

A state or a computed value that exists once for each pair of things, such as a decision for each photo and model version or a score for each replay run and truth row, belongs to an entity of the pair. The key and the `fixed` fields of the entity name the two things, and the machine or the `derive` is declared on the entity:

```
Audit key (photo, version) passive {
    photo: Photo fixed
    version: ModelVersion fixed
}
scope Audit 2
Decision of Audit : {Pending, Rejected} init Pending cyclic
```

Each instance of `Audit` stands for one pair, so the copy of `Decision` that belongs to it holds the decision for one photo and one version.

## Events without a machine

An event that changes nothing, or that changes machines and fields that it does not own, is declared without a machine. `BorderSnap` requires one of two permissions and is refused when the vertex is invalid. `ReopenFiltered` sets every selected task back to `Waiting`, and changes nothing when a selected task is neither `Waiting` nor `Done`:

```
event BorderSnap @PoseLabel, PoseReview {
    Vertex = Invalid => reject as bad_vertex
    else accept
}
event ReopenFiltered @ReopenTask {
    (all t in Task: t.picked = Yes => t.Flow in {Waiting, Done})
        => all t in Task: t.picked = Yes => t.Flow' = Waiting
    else reject
}
```

The parts mean:

- `event <Name> @<actors> { … }` declares the event. Its name shares the names of the module, and the `@` list takes actors, permissions, and `time`, as it does for an event of a machine.
- `event <Name>(<p> in <Set>) @<actors> { … }` declares an event with parameters, which follow the rules of the parameters of an event of a machine.
- A clause is `<guard> => <outcome>` or `else <outcome>`, and it takes `@<actors>`, `assuming`, and `as <tag>` as a clause of a machine does.
- The outcome is `reject`, `ignore`, `accept`, or a list of changes joined with `&`. `accept` means that the event succeeds and changes nothing, so it needs an actor, while `reject` and `ignore` name none.
- A change is `<Machine>' = <State>` for a machine that belongs to no entity, `<Instance>.<Machine>' = <State>` or `<Instance>.<field>' = <Value>` for a named instance, or a change for every instance that starts with `all`, and it follows the rules of a change in a clause of a machine.
- A clause names no `this` and sets no counter, because the event has no instance and no counters.
- The checker treats the event as the event of a machine with one state. Every actor is defined, a clause that accepts or changes has an actor, a clause that `time` causes has a time limit, the clauses cover every case or end with `else`, and two clauses that apply in one case give one outcome.
- The changes take part in the checks of the module like the changes of a clause of a machine, so invariants and properties see them, and a state that only such an event enters or leaves is reachable and is not a trap. A clause that changes nothing adds no step.
- `import` carries an event without a machine like a machine. An importing module includes it in its checks when it changes an included imported machine or a run names it, and the findings about the event belong to the module that declares it.

## Steps across files

A module imports only the files of its own rank or below, so a rule in which an event of one file changes the state of another file in the same step takes one of two forms. A reaction lets the importing module add its own changes to the step of an imported event. An applied event lets a clause of the importing module take the changes of an imported event without a machine in its own step.

### Reactions

`members.pdl` withdraws a member, and the importing module flags a badge in the same step when the gate is open:

```
import "members.pdl"
Badge : {Clear, Flagged} init Clear cyclic
on Member.Withdraw {
    Gate = Open => Badge' = Flagged as flag
}
text { Member.Withdraw.flag why "탈퇴하면 표시한다." source "회원 규칙 8절" }
```

A reaction follows these rules:

- `on <Machine>.<Event> { … }` names an event of an imported machine, and `on <Event> { … }` names an imported event without a machine. An event that the module declares, or a name that is no imported event, is `UNDEFINED`, because the clauses of an own event set the machines of the module directly.
- A clause is `<guard> => <changes>` or `=> <changes>`, with an optional `assuming` list and `as <tag>`. A reaction refuses nothing and has no actor of its own, so `else`, `reject`, `ignore`, `accept`, an actor, a counter, and an applied event in a reaction are syntax errors.
- The reaction takes part in every step in which the imported event takes a clause with changes. A `reject`, `ignore`, or `accept` clause of the event takes no step, so the reaction adds nothing there.
- The guard and every condition of a change read the state before the step, as a guard of the event does. `this` names the instance of the copy of the imported machine that takes the step, and a parameter of the imported event is read by its name.
- Each clause whose guard holds adds its changes, and the changes follow the rules of the changes of an event without a machine. Two changes of the step that set one variable to different values are a `CONTRADICTION` at the line of the reaction.
- A change sets a machine or a `var` field of the module. A change of an imported machine is `UNDEFINED`, because the machine is read-only.
- The `text` block attaches a rationale and a source to a clause as `<Machine>.<Event>.<tag>` or `<Event>.<tag>`.
- `import` carries a reaction like a machine, so a module that imports the module with the reaction takes the same step. The grouping of imported states treats such a reaction as a reaction of the module, so the machines that it changes stay apart from the machines of the event that it answers.

### Applied events

`members.pdl` declares an event without a machine that locks the gate, and the importing module locks the gate in the step that stops the alarm:

```
event LockGate @Keeper {
    Lock = Unlocked => Lock' = Locked
    else reject
}
```

```
Alarm.Stop @Guard {
    Alarm = On & Lock = Unlocked => Alarm' = Off & LockGate
    else reject
}
```

An applied event follows these rules:

- A name without a next value among the changes of a clause applies that event. The event is an event without a machine of an imported file and takes no parameters, so an event of the module, an event of a machine, and an event with parameters are `UNDEFINED`, and a name with a dot is a syntax error.
- The step applies the changes of the clause of the event that holds in the state before the step, together with the changes of the clause. An `accept` or `ignore` clause of the event adds no change.
- When the event refuses, because a `reject` clause holds or no clause holds, the clause cannot take its step. The checker reports a case in which the guard of the clause holds and the event refuses as a `CONTRADICTION` at the line of the clause, and the event of the clause is refused in that case.
- An event that a clause of the checked module or of a file it imports applies happens only in the steps of the clauses that apply it. An applied event may apply further imported events.

### Checks of each file

The checks of each module change as follows:

- The file that declares the imported event checks the event without the reactions and the clauses that apply it. An event without a machine that another file applies stays an event that its actors can cause at any time there, so its invariants and properties hold whenever the other file applies it. The findings about the event and its machine belong to that file, as for every imported machine.
- The module with a reaction or an applied event checks the combined steps. Its invariants, properties, unreachable states, and traps see the changes of the reactions and the cases of the applied events, and the module includes the imported machine of each event that it answers or applies with the machines that the guards of the event read.
- A module that imports the module with the reaction or the applied event checks the same combined steps once its checks include the machines that they change, and the findings about the reaction or the clause belong to the module that declares it.
- When the checks count imported states once for each group, an imported event that a reaction answers is explored with the rest of the module. Its copy without the changes of the reactions tells the imported states apart, and the module reads only the conditions that the reactions add, so the groups of the imported states keep the steps of the reactions.

## Permissions

A rule is a tuple of an actor, an action, and an entity, with a condition:

```
actor Operator, Auditor
external Hook
action Approve by (Operator) on (Order), View
permit Operator Approve Order: Status = Active
forbid Operator Approve Order: Status = Closed as closed
forbid * Delete Order
permit Auditor View Order requires Reason
```

The statements mean:

- `actor` declares an internal role, and `external` declares a system outside the product definition.
- `action` declares what an actor can do, optionally restricted to actors with `by` and to entities with `on`.
- `permit` and `forbid` take an actor, an action, and an entity, each of which may be `*`, followed by an optional `:` and a formula.
- `requires <Name>` names an item that the actor must supply, which differs from a permission that an event requires.
- `as <tag>` names a rule, so that the `text` block can attach a rationale to it. A rule tag cannot repeat the name of a definition.

A combination of an internal actor, an action, and an entity that is not passive is a hole in every world of the conditions that no rule covers. The language never reads silence as permission, because its purpose is to find the cases that the writer did not think of.

The rules of an imported file cover the combinations of the importing module like its own rules:

- A combination that an imported file also checks with every rule that matches it belongs to that file. The importing module reports no finding about it, and its generated document lists neither the imported rules nor the combination.
- A combination that only the importing module checks, such as an imported action on an entity of the module or an imported combination that a rule of the module also matches, is checked with every matching rule, imported or not. The checks include the imported machines that those imported rules read.
- The findings about an imported rule itself, such as an undefined name, belong to the file that declares it.

A permission names something that an account may do, and an actor is a role that grants permissions:

```
permission ApprovePartner, ViewNotice
actor Manager grants ApprovePartner, ViewNotice
Member.Approve @ApprovePartner {
    Member = Applied => Member' = Partner
    else reject
}
```

The statements mean:

- `permission` declares permissions. The business manages roles while the system runs, so a permission that no actor grants is not a hole.
- `grants` after a single `actor` lists the permissions that the role holds.
- A permission in the `@` list of an event, a clause, or a screen stands for any account that holds it, and the generated document names it that way.
- `permit` and `forbid` take only actors.

## Assumptions, invariants, properties, and laws

The statements look like this:

```
assume reviewed_only_when_closed: Review = Approved => Status = Closed
inv confirmed_is_paid: Booking = Confirmed => Payment = Paid
prop never_both: always !(Task = Done & Photo = Bad)
prop can_refund: always Booking = Cancelled & Payment = Paid => can Payment = Refunded
prop closes: reachable Task = Done
law month_order: Order.placed_on < next(Order.placed_on)
```

The statements mean:

- `assume` states a formula that the product definition takes as given, and no check verifies it.
- `inv` states a formula that the product definition must keep.
- `prop` states a property that the checker verifies and never assumes. `always` requires the formula in every reachable state, and `reachable` requires it in at least one.
- `can <formula>` inside a `prop` holds in a state from which some sequence of transitions leads to a state that satisfies the formula.
- `eventually <formula>` inside a `prop` holds in a state from which every fair run reaches a state that satisfies the formula. A `prop` that starts with `eventually` requires it in every initial state.
- `fair <Machine>.<Event>` assumes that the event happens when it stays possible without end, and for an event with parameters it assumes that the event happens with some value. An event without a machine takes no `fair` statement.
- `law` compares two terms with `=`, `<`, `>`, `<=`, or `>=`. The checker verifies that both sides have the same time unit and that the laws can hold together.
- The functions `next` and `before` shift a time value, and `month_of` converts a `Day` to a `Month`.
- `assuming <unknowns>` at the end of an `assume`, `inv`, `prop`, `fair`, or `law` statement names the unknowns that it depends on, as it does for a clause, a rule, a constant, a computed value, and a screen.

## Defined variables

A field without a mark and an enum variable change between transitions, so the checker reads any value of them that the assumptions allow. An `assume` reads the value that the step starts with, so an assumption that ties such a value to a machine refuses every step that changes the machine. `define` instead ties the value to the state that every formula reads, before and after each step. `basic_trade.pdl` holds whether a filtering request is open as a field, and `filtering_request.pdl`, which imports it, ties the field to its requests:

```
define TradingParty.open_request {
    (some r in FilteringRequest: r.party = this & r.Request = Requested) => OpenRequestExists
    else NoOpenRequest
}
```

The statement follows these rules:

- `define <Entity>.<field> { … }` binds a field without a mark, and `define <Enum> { … }` binds an enum variable. A `fixed` or `var` field, a machine, and a counter are `UNDEFINED`, because the events set them.
- A case is `<formula> => <Value>`, and `else <Value>` ends the block with the value that holds when no case does. A case reads what a guard reads, and `this` names the instance of the field. A case that starts with a quantifier takes parentheses.
- Every value is a value of the field or the enum. Two cases that give different values and can hold together are a `CONTRADICTION`, and a define that reads its own variable, also through another define, is `UNDEFINED`.
- The checker replaces every comparison of the variable with the cases, also in the guards of an imported machine, so the variable takes the value of its cases in every state.
- `import` carries a define like an `assume`. The file that declares the variable keeps checking it as a value that changes between transitions, and the module that declares the define and every module that imports it check the defined value. The checks of the module that declares the define include the imported machines that its cases read, also when no other statement reads the variable. A module that imports the define and never reads the variable leaves it to its file. Two files that define one variable are a `DUPLICATE` in a module that imports both and `INCONSISTENT` in one product definition.

## Named conditions and paths

A `pred` names a formula and a `fun` names a path, and both take parameters:

```
pred is_paid(p): p.paid = Yes
pred payable(): Payment = Unpaid & Booking = Requested
fun bill(p): p.Billing
prop paid_first: always all p in Parcel: bill(p) = Settled => is_paid(p)
```

The rules are:

- A use stands for the body with each parameter replaced by the given name or path, so a `pred` fits wherever a formula does and a `fun` wherever a path does.
- A parameter has no type. The checker reports a wrong use through the formula that the use stands for.
- A definition cannot use itself, directly or through another definition.
- A quantifier inside a definition cannot bind a name that a use passes in.
- `import` carries a definition into the importing file and into every file that imports that one, so a module states a condition such as an authenticated session once and other modules use it by name. A definition that the importing module declares again under the same name is a `DUPLICATE`, and an error inside the body of an imported definition is reported at the line of the file that declares it.
- The body of a `pred` cannot hold `can` or `eventually`.

## Runs

A run replays events from a start state and states the expected end:

```
run lock_after_two: Account = Active & limit = 1 -> Fail, Fail -> Account = Locked
run pay_then_cancel: Booking = Requested & Payment = Unpaid
    -> Payment.Pay, Booking.Cancel, Payment.Refund
    -> Booking = Cancelled & Payment = Refunded
```

The forms mean:

- A run of one machine starts with `<Machine> = <State>`, lists events by name, and ends with one state of the same machine.
- The conjuncts after the start state give values to enums and constants. The run is replayed once for every world that satisfies them, and it passes only when every replay passes.
- A run of several machines writes each event as `<Machine>.<Event>` and names a state for each machine at the start.
- A run of several machines writes an event without a machine by its name alone, and a run that lists only events without a machine is a run of several machines too.
- A run applies the clause of an event that holds, or its `else` clause when no other clause holds. A `reject` or an event with no clause that holds fails the run, and `ignore` and `accept` change nothing.
- An event with parameters takes one value for each parameter in parentheses, as in `RecordCause(Blur)`, `Report.RecordCause(none)`, or `Mark(Glare)`, and the run applies the copy for those values. A missing value, an extra value, or a value outside the range of a parameter is `UNDEFINED`.

A guard that reads a constant is false in a run that gives the constant no value, and so is the condition of a change that reads a value that the run does not give, so the run refuses the event. A run of several machines cannot name the copy of one instance.

## Views and computed values

The statements look like this:

```
derive Standing of Reader from LoanState mixed Mixed
derive Total of Settlement : Money from SettlementRow, Adjustment.amount
```

The statements mean:

- `derive … from <Enum> mixed <Value>` defines a status of an entity that is computed from the enum values of its linked rows. The status takes the given extra value when the rows differ.
- `derive … : <Type> from <sources>` declares a value of an entity that is computed and not stored. It names the type and the entities, fields, machines, and other computed values that the value is computed from.
- The type of a computed value is a built-in type, an enum, or an entity, with `?` for a value that can be absent.
- A source of a computed value is linked to the entity by a field in either direction. A machine of an entity is linked through that entity, and a machine that belongs to no entity and an enum need no link.
- A source names one link. A value that reads a field two links away names a computed value of the entity in between, which states that link in turn.
- A computed value that the module imports is a source like its own. The file that declares it reports its findings, and the generated document of the importing module shows its label without listing it.
- `screen <Name> of <Entity> shows <items> @<openers>` inside a module is the earlier form of a screen. The compiler still accepts it and reports `DEPRECATED`, because a screen belongs in a design file.

A computed value states its inputs and never its calculation, because calculation logic is outside the scope of the language.

## Unknowns

An unknown records something that the product definition does not yet decide:

```
unknown value limit_decided { label "제한 횟수" source "회의록 12행" provisional "3회" verified yes }
unknown structure channel_relation { label "채널과 계정의 관계" source "ERP-PLANNING.md 120행" }
```

The policy is `value` or `structure`, and the attributes are:

- `label` gives the wording that the generated document shows for the unknown.
- `source` names where the question came from and is required.
- `provisional` is the temporary decision for a value unknown and is required for one.
- `verified yes` records that the business confirmed the decision, and `verified no` that it has not.
- `open yes` marks a question that the business has not answered, so the document lists it as an open item instead of an assumption.

Another policy, another attribute, an attribute given twice, or a `verified` or `open` value other than the word `yes` or `no` is a syntax error. An unknown shares the names of the module, so an unknown named like another definition is a duplicate.

Modules share one question by declaring it in a file that they import. An importing module reports the findings of an imported unknown only when one of its own statements assumes it, at the line of the file that declares it.

An unknown value is a parameter inside a rule, such as a limit or a count. A provisional decision lets the build pass, and the generated document lists the decision as an assumption until it is verified. A provisional value changes what a rule says but not the shape of what the model checks, so every other check stays valid. An unknown structure is the existence of a concept or a relation between sets, and the build fails until the structure is decided, because a guessed structure would turn a passing build into a misleading one.

## Display text

The `text` block holds the wording of the generated document, keyed by name:

```
text {
    module "예약과 결제"
    Booking "예약" why "고객이 요청한 예약 한 건이다."
    Booking.Requested "요청됨" stored "REQUESTED"
    Booking.Confirm "확정" why "직원이 결제를 확인하고 확정한다."
    Account.Fail.lock why "한도에 닿으면 잠근다." after "즉시" source "보안 정책 3절"
    closed why "종료된 주문은 승인하지 않는다." source "운영 회의록 12행"
    confirmed_is_paid why "확정한 예약은 결제를 마친 예약이다." source "결제 정책 2절"
    Status.Active "활성" stored "ACTIVE"
    Order.placed_on "주문일" why "주문을 넣은 날이다."
    Standing "이용자 상태" mixed "혼합"
}
```

The entries mean:

- A string after a name is its label, and `why` gives its rationale.
- `<Enum>.<Value>` and `<Machine>.<State>` label a value or a state, and `stored` gives the text that a database holds for it. Two values of an enum cannot share a stored text. Two states of a machine can share one when another column tells them apart, and the `why` of the states says which column does.
- `<Entity>.<field>`, `<Machine>.<Event>`, and `<Machine>.<Counter>` label a member. A field and an event also take `why`, and the rationale of an event covers every clause of it.
- `<Machine>.<Event>.<tag>` and the tag of a rule attach a rationale to a clause or a rule, and `after` records a time limit of a clause as text.
- `<Machine>.<Event>.else` names the `else` clause of an event, and `<Machine>.else` names the `else` clause of the machine declaration. `<Machine>.else` takes only `why` and `source`, which become the rationale and the source of that clause in every event that receives it.
- `<Event>` labels an event without a machine and takes `why`, `<Event>.<tag>` attaches a rationale and an `after` to a clause of it, and `<Event>.else` names its `else` clause.
- `source` names where a rule, a clause, an `else` clause, an event of a machine, an event without a machine, an `inv`, an `assume`, a `prop`, or a `law` comes from, such as a meeting record, and the generated document shows it under the item. A missing source is no finding.
- `mixed` labels the extra value of a derivation.

An entry can name a definition that the module imports. An entry that names nothing in the module is a syntax error, and so is an entry that gives a name a label or a rationale that the name cannot hold or gives one attribute twice.

The Korean document names a field that a change sets through an event input or a quantified variable by the labels of the path, such as `고른 거래 조회의 거래 가능 여부 = 보유중` for `l.badge' = Held`, and writes `none` as `없음`. A name without a label keeps its identifier.

## Layers

A product definition has a concept layer and a design layer. The modules are the concept layer, which holds the workflows, rules, and constraints of the business. The design files are the design layer, which holds the screens that present the concepts.

A rule that still holds when a screen is replaced by another screen or by an API belongs to the concept layer. A machine named after a control is such a rule under the wrong name: `SplitToggle`, which cannot turn off while a split quantity is entered, becomes `SplitMode` in a module, and a design file records that a toggle triggers its events. A permission to view something is a business rule too, so a module declares it and a screen only names it.

Only the design layer names the other layer. A module holds no design screen and imports no design file, and no design file changes a finding or the level of a module.

## Design files

A design file is a file with the `.pdl` extension that starts with `design <name>` and sits in the directory of the modules of its product definition. It holds screens and one `text` block, and any other statement is a syntax error:

```
design edi_input

screen EdiInput @EditEdiRow {
    shows EdiRow.quantity, EdiRow.inpatient_quantity, SplitMode
    triggers SplitMode.TurnOn, SplitMode.TurnOff, Task.Save
    assuming toggle_scope
}

text {
    design "EDI 입력"
    EdiInput "EDI 입력 화면" note "표 형태로 행을 입력한다."
    EdiInput.SplitMode.TurnOn note "표 상단의 토글로 실행한다."
    EdiInput.EdiRow.inpatient_quantity note "구분 입력 상태에서만 칼럼을 표시한다."
}
```

The parts mean:

- `screen <Name> @<openers> { … }` declares a screen, and the `@` list names the actors or permissions that open it.
- `shows` lists what the screen displays, which are fields written as `<Entity>.<field>`, enums, machines, counters, and derived values.
- `triggers` lists the events that the screen causes, each written as `<Machine>.<Event>` or as the name of an event without a machine.
- `assuming` names the unknowns that the screen depends on. A design file declares no unknown of its own.
- An opener, a shown item, and a triggered event are the links of a screen. A link names a definition of any module in the directory, so one screen spans several modules and several screens share one event.
- In the `text` block, `design` labels the file, `<Screen>` takes a label and a `note`, and `<Screen>.<link>` takes a `note`, where the link is written as the screen lists it.

A `note` is prose about how the screen presents a link, such as a control, a position, or a condition of display. The language gives such detail no statement of its own.

The compiler checks a design file against the other files of its directory and reports these findings:

- `UNDEFINED`: a link or an assumption names nothing that a module of the product definition defines.
- `DUPLICATE`: a screen is defined twice, a screen lists a link twice, or the design shares its name with another file of the product definition.
- `MISSING`: a file beside the design cannot be read as a product definition file, so the links are not checked.

A design file reaches no level. `pdl build` writes a document that lists the links of each screen with the module that defines each one.

## Findings

A finding is one hole or one note that the compiler reports about a module, with a kind, a source file and line, and a message. A finding with a counterexample also retells it as a sentence in the labels of the `text` block, which names the actor, the event, and the parameter values of each step and the values that the counterexample ends with. A blocking finding fails the build. The blocking kinds at the default required level are:

- `SYNTAX`: the module or a file it imports does not follow this reference.
- `UNDEFINED`: a name is used but not defined, a clause sets a field without the `var` mark, a counter of another machine, or an imported machine, a value is outside the set of a field, a parameter ranges over a set that is not an enum or a scoped entity, a `fair` statement names an event whose guard reads a free value, a reaction names no imported event, or a clause applies an event that is not an imported event without a machine and without parameters.
- `DUPLICATE`: a name or enum value is defined twice.
- `CONTRADICTION`: two rules or two clauses give different outcomes for the same case, two changes of one clause or of the reactions to one step set one variable to different values, a clause applies an imported event that refuses in a case where the guard of the clause holds, the assumptions exclude every case, or two laws cannot hold together.
- `UNCOVERED`: a combination of actor, action, entity, and condition world, a state, event, and guard world, or an event without a machine and a guard world, has no rule.
- `OWNERLESS`: a transition or a clause that accepts an event has no actor.
- `INAPPLICABLE`: a rule applies an action to an actor or entity that the action declaration excludes.
- `UNREACHABLE`: a state cannot be reached from the initial state once guards and counters are applied.
- `TRAP`: a state cannot reach a final state, or in a cyclic machine cannot return to the initial state.
- `UNHANDLED`: a state that is not final has no clause for an event.
- `SCENARIO_FAILED`: a run is refused by a machine or by an event without a machine, or ends in a different state than expected.
- `UNIT_MISMATCH`: a law compares values of different time units, or a formula orders values that are not numbers.
- `INVARIANT_VIOLATED`: an invariant fails in some reachable combination of machine states, and the message gives the event path.
- `ASSERTION_FAILED`: a `prop` statement fails, and the message gives the event path or the events that can repeat forever.
- `OVERFLOW`: a counter can exceed its maximum.
- `UNKNOWN_STRUCTURE`: the model structure is undecided.
- `UNKNOWN_VALUE`: an unknown value has no provisional decision.
- `MISSING_SOURCE`: an unknown has no source.
- `MISSING`: a required part, such as an initial state or the time limit of a clause that `time` causes, is absent.
- `TOO_LARGE`: a check that only enumeration can run would pass the enumeration limit and was not run, or the solver did not decide a check within its time limit.
- `INCONSISTENT`: two modules of one product definition define a name in conflicting ways.

The non-blocking kinds are notes:

- `UNVERIFIED`: a provisional decision has not been confirmed by the business.
- `UNREFERENCED`: a declared name that no file of the product definition uses, which is an unknown value that no statement, clause, or screen assumes and that `UNVERIFIED` does not report, or a permission that no event, clause, or screen requires. Only `pdl consistency` reports it, because another module or a design file can use the name.
- `LABEL_DIFFERS`: two modules label one name differently.
- `REDECLARED`: two files declare one unknown, so the modules ask the question twice instead of sharing it through `import`.
- `DEPRECATED`: a module holds a screen, which a later release refuses.
- `RACE`: two events that clauses with different actors cause are both accepted in one reachable state, and the two orders of processing them end in different states or one order refuses the second event. Each pair of events is reported once at the first state where it races. The generated document lists each race under concurrent requests by the events that lead to its state and the values on which the two orders end differently, leaving out the values that the guards read, and says that only the first request takes effect when each order refuses the second event. A pair with an event that the module imports is left out, and so is a module whose states pass the enumeration limit.
- `UNTRIGGERED`: a permission causes an event of a machine or an event without a machine that no screen triggers. `pdl consistency` reports it once the product definition has a design file, and it leaves out an event that only actors cause, because an actor can be a background job without a screen.

Each kind except `UNREFERENCED`, `LABEL_DIFFERS`, `REDECLARED`, `DEPRECATED`, `UNTRIGGERED`, and `RACE` bounds the level that a module reaches. A module reaches a level when no finding bounds that level or a lower one. The levels, from the lowest, are:

- `poc`: the defined parts do not contradict each other. `SYNTAX`, `UNDEFINED`, `DUPLICATE`, `CONTRADICTION`, `UNIT_MISMATCH`, `INCONSISTENT`, and `MISSING` bound it.
- `logical`: every case is covered and checked. `UNCOVERED`, `UNHANDLED`, `OWNERLESS`, `INAPPLICABLE`, `UNREACHABLE`, `TRAP`, `OVERFLOW`, `INVARIANT_VIOLATED`, `ASSERTION_FAILED`, `SCENARIO_FAILED`, and `TOO_LARGE` bound it.
- `usable`: every structure is decided and every provisional value has a source. `UNKNOWN_STRUCTURE`, `UNKNOWN_VALUE`, and `MISSING_SOURCE` bound it.
- `confirmed`: the business has confirmed every provisional decision. `UNVERIFIED` bounds it.

`--require <level>` of `pdl build` and `pdl check` sets the level that a module must reach, and `usable` is the default. A finding is blocking when it bounds the required level or a lower one, so the blocking and non-blocking kinds listed earlier hold for the default. The generated document states the level that the module reaches.

## Modules of one product definition

A product definition splits into modules that the compiler builds one at a time, and `pdl consistency` compares them. Entities of the same name may list different fields, because a module lists only the slice of an entity that it uses, and a term is a stub that another module may model. Two modules conflict when they define one name as different kinds of thing, give an enum different values or stored texts, give a field different types, declare different keys, fix a shared field in one module only, give a constant different ranges, give one actor different permissions, describe one machine differently, including the parameters of its events, each declare an event without a machine of the same name in their own file, which a product definition defines once, or give one unknown a different policy, provisional decision, `verified` flag, or `open` flag, where an omitted flag means `no`. Whether an entity is passive and which actors and entities an action names may differ, because each module covers the permission rules of its own slice. The source of an unknown may differ, because one question can come from several places.

`pdl consistency` also reads the design files of the product definition. A screen that two design files define, or that shares its name with a definition of a module, is a conflict.

## Comparing versions

`pdl diff <old> <new>` compares two versions of a product definition, and `pdl diff <paths> --base <revision>` compares the paths with the product definition files of a git revision, which it reads into a temporary directory without changing the repository. Modules and design files are paired by name, a pair whose files and imported files are unchanged is left out, and each changed module reports:

- The level that each version reaches and the findings that the new version adds or resolves, paired by their keys.
- The definitions that the module itself declares and the new version adds, removes, or changes, with the values, states, events, or fields that a change adds or removes.
- The states of each machine that the new version newly reaches or no longer reaches. A module whose states pass the enumeration limit in either version is reported without this comparison.
- The outcome of each state and event of a machine and of each event without a machine that changes, written as its guards and its next state or handling.
- Each incompatible stored text: a value or state whose stored text the new version changes, drops, or removes with the value or the module. Existing data can hold the old text, so each one needs a migration of that data. A new value or a new stored text is compatible.

`--format json` prints the same changes, and the command fails only when a file cannot be read or parsed.

## Stored texts

`pdl stored <paths>` prints the stored texts of every module as one JSON snapshot, which maps each enum and each machine to its values or states that have a stored text. An app commits the snapshot and compares the values that its code and its database constraints hold with it, so a test of the app needs neither the product definition nor the compiler:

- `--output <file>` writes the snapshot to the file.
- `--check <file>` compares a snapshot with the product definition, names each value whose stored text differs, and fails when one does.
- Two modules that give one enum or machine different stored texts are `INCONSISTENT`, and the command fails.

## Test scenarios

`pdl scenarios` writes event sequences for testing an implementation of each module:

- An accepting scenario is the shortest path that ends with a clause in one of its source states. The scenarios together apply every clause of the module in every source state that the module reaches, and the copies of a clause for instances, parameter values, and cases count once.
- A refusing scenario is the shortest path to a state of a machine that refuses an event, followed by that event. Each state and event that a machine refuses is shown once, including a final state, and an instance after the first and an imported machine are left out.
- Each scenario names the actor of each step, the parameter values and the free values that its guard reads, and the values that change. An accepting scenario that names no instance copy, reads no free value other than a parameter, and gives no fixed field is also written as a run of several machines, which `run` replays.
- A module without a machine has no scenario, and a module whose states pass the enumeration limit is reported without one.
- `--format json` prints each scenario with its steps, the values at its start and its end, which is `null` for a refusing scenario, the clauses that it applies, its run, and its sentence.

`--output <file>` writes the scenarios of every module as one JSON snapshot, and `--check <file>` compares a snapshot with the product definition, names each module and scenario that differs, and fails when one does. An app commits the snapshot and replays each scenario against its implementation, so a test of the app needs neither the product definition nor the compiler:

- The snapshot maps each module name to `enumerated` and its `scenarios`. Each scenario has its `steps`, each with an `event`, a `machine`, the `actors` that may cause it, and the `chosen` parameter and free values, and the values at its `start` and its `end`.
- The snapshot leaves out lines, run names, and sentences, and a scenario takes the same path wherever the module declares its statements, so an edit to comments, labels, or the order of declarations keeps the snapshot.
- A step names an event by its `machine` and `event`, and an event without a machine by its `event` alone. The machine of an instance copy is written as `<Instance>.<Machine>`, such as `Order1.Flow` for the copy of `Flow` that belongs to `Order1`.
- A replay sets up the values at the start, sends the steps as requests of the app, and compares the values of the app with the end, or checks that the app refuses the last step and keeps its values. The app maps each event to its request and each state to the text it stores, which the snapshot of `pdl stored` gives, and fails a replay with an event that it does not map.
- Two modules of one name are `INCONSISTENT`, and the command fails without writing.

A passing replay shows that the app agrees with the product definition on the steps of the scenarios. It does not check other paths, a module without scenarios, the outcome of two events that happen together, which `RACE` reports, or the calculation of a computed value, and it relies on the code of the app that reads its stored data as the values of the module.

## Complete example

The following module builds clean:

```
module door

actor Guard
Door : {Closed, Open} init Closed cyclic

Door.Unlock @Guard {
    Door = Closed => Door' = Open
    else reject
}
Door.Lock @Guard {
    Door = Open => Door' = Closed
    else reject
}

text {
    module "문"
    Guard "경비원"
    Door "문"
    Door.Closed "닫힘"
    Door.Open "열림"
    Door.Unlock "열기"
    Door.Lock "잠그기"
}
```
