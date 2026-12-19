import contextlib
import io
import json
import subprocess
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from unittest import mock

import z3

from pdl.checks import (
    Finding,
    Index,
    Step,
    Witness,
    analyze,
    check,
    check_design,
    check_machine,
    check_system,
    compile_text,
    entering,
    evaluate,
    first_of_swaps,
    interchangeable,
    kind_level,
    observation,
    open_worlds,
    stuttered,
    stuttering_classes,
    without_unread_imports,
)
from pdl.cli import check_consistency, main
from pdl import composite
from pdl.composite import split_conditions
from pdl.ground import expand
from pdl.model import TIME_ACTOR
from pdl.narrate import Teller, narrate, narrate_refusal
from pdl.prose import Names, has_final_consonant
from pdl.diff import compare_trees, reached
from pdl.scenarios import differences as snapshot_differences, generate, record as snapshot_record
from pdl.project import beside, compare, load
from pdl.render import contradicts, decision_tables, distinguishing, render, render_design
from pdl import syntax
from pdl.format import to_text
from pdl.model import And, Atom, Change, Design, ForAll, InSet, Module, Not, Or
from pdl.solver import Encoder
from pdl.syntax import PdlSyntaxError, parse_module

LIBRARY = """
module library

term Renewal

LoanState : {Active, Returned, Lost}
ListGroup : {Lending, Returning}
DeskStatus : {Open, Closed}

EditReason key (text) passive {
    text: Text
}

Reader key (card) passive {
    card: Text
}

LoanRecord key (id) {
    id: Text
    reader: Reader
    state: LoanState
    lent_on: Day
    due_month: Month
    returned_on: Day?
}

actor Librarian
actor Member
external Archive
action Lend by (Librarian) on (LoanRecord)
action Extend by (Member, Librarian) on (LoanRecord)
action EditRecord by (Librarian) on (LoanRecord)

permit Librarian Lend LoanRecord: DeskStatus = Open as open_desk
forbid Librarian Lend LoanRecord: DeskStatus = Closed as closed_desk
permit Member Extend LoanRecord: LoanState = Active assuming renewal_limit as extend_active
forbid Member Extend LoanRecord: LoanState = Returned as extend_returned
forbid Member Extend LoanRecord: LoanState = Lost as extend_lost
permit Librarian Extend LoanRecord as librarian_extends
permit Librarian EditRecord LoanRecord: LoanState = Active requires EditReason as edit_active
permit Librarian EditRecord LoanRecord: LoanState = Returned requires EditReason assuming editing_actor as edit_returned
forbid * EditRecord LoanRecord: LoanState = Lost as edit_lost

law due_after_lent: LoanRecord.due_month = next(month_of(LoanRecord.lent_on))

derive ReaderStanding of Reader from LoanState mixed Mixed
screen LoanList of LoanRecord shows ReaderStanding, ListGroup
screen LoanDetail of LoanRecord shows LoanRecord.state, LoanRecord.lent_on

MonthlyReview : {Preparing, Reviewing, Closed} init Preparing cyclic
MonthlyReview.BeginMonth @Librarian {
    MonthlyReview = Preparing => MonthlyReview' = Reviewing assuming month_starter as begin
    MonthlyReview = Reviewing => ignore
    MonthlyReview = Closed => ignore
}
MonthlyReview.Finish @Librarian {
    MonthlyReview = Reviewing => MonthlyReview' = Closed
    MonthlyReview = Preparing => ignore
    MonthlyReview = Closed => reject
}
MonthlyReview.Reopen @Archive {
    MonthlyReview = Closed => MonthlyReview' = Preparing
    else reject assuming unlisted_events
}

unknown value renewal_limit { label "연장 횟수 제한" source "도서관 규정집 3쪽" provisional "한 건당 한 번만 연장할 수 있다" }
unknown value editing_actor { label "기록을 고치는 주체" source "도서관 규정집 5쪽" provisional "사서가 고친다" verified yes }
unknown value unlisted_events { label "흐름에 적지 않은 사건의 처리" source "운영 회의록" provisional "적지 않은 사건은 일어나지 않는 것으로 본다" }
unknown value month_starter { label "월 점검을 시작하는 주체" source "운영 회의록" provisional "사서가 시작한다" open yes }

text {
    module "도서관 대출 규칙"
    Renewal "연장" why "회원이 반납 기한을 늦추는 행위다."
    LoanState "대출 상태" why "대출 한 건이 가질 수 있는 상태다."
    LoanState.Active "대출 중"
    LoanState.Returned "반납됨"
    LoanState.Lost "분실"
    ListGroup "목록 구분" why "대출 목록을 가르는 화면의 구분이다."
    ListGroup.Lending "대출"
    ListGroup.Returning "반납"
    DeskStatus "창구 상태" why "사서가 창구를 열었는지를 나타낸다."
    DeskStatus.Open "열림"
    DeskStatus.Closed "닫힘"
    EditReason "수정 사유" why "대출 기록을 고친 이유이며 기록마다 남긴다."
    EditReason.text "사유 문구"
    Reader "이용자" why "도서관에 등록한 사람이다."
    Reader.card "회원증 번호"
    LoanRecord "대출 기록" why "대출 한 건이다. 책 한 권마다 한 건이 생긴다."
    LoanRecord.id "식별자"
    LoanRecord.reader "이용자"
    LoanRecord.state "대출 상태"
    LoanRecord.lent_on "대출일" why "책을 빌려 간 날이다."
    LoanRecord.due_month "반납월"
    LoanRecord.returned_on "반납일"
    Librarian "사서"
    Member "이용자 계정"
    Archive "서고 시스템"
    Lend "대출 처리"
    Extend "연장"
    EditRecord "기록 수정"
    open_desk why "창구가 열려 있을 때만 대출을 처리한다."
    closed_desk why "창구가 닫히면 대출을 처리하지 않는다."
    extend_active why "대출 중인 책만 연장할 수 있다."
    extend_returned why "반납한 책은 연장할 수 없다."
    extend_lost why "분실한 책은 연장할 수 없다."
    librarian_extends why "사서는 상태와 무관하게 연장을 처리한다."
    edit_active why "대출 중인 기록은 사유를 남기고 고친다."
    edit_returned why "반납한 기록도 사유를 남기고 고친다."
    edit_lost why "분실 처리한 기록은 고칠 수 없다."
    due_after_lent why "반납월은 대출일의 다음 달이다."
    ReaderStanding "이용자 상태" why "이용자의 대출 기록마다 상태가 다를 수 있다." mixed "혼합"
    LoanList "대출 목록" why "목록에서 이용자별 상태를 한눈에 본다."
    LoanDetail "대출 상세"
    MonthlyReview "월별 대출 점검" why "점검은 이용자별, 월별로 따로 진행되며 매달 반복된다."
    MonthlyReview.Preparing "준비 중"
    MonthlyReview.Reviewing "점검 중"
    MonthlyReview.Closed "마감"
    MonthlyReview.BeginMonth "월 점검 시작"
    MonthlyReview.BeginMonth.begin why "매달 점검이 시작되면 사서가 기록을 살핀다."
    MonthlyReview.Finish "점검 마감"
    MonthlyReview.Reopen "다시 열기"
}
"""

UNCOVERED_LIBRARY = """
module small_library
actor Librarian
action Lend by (Librarian) on (LoanRecord)
LoanState : {Active, Returned}
LoanRecord key (id) {
    id: Text
    state: LoanState
}
permit Librarian Lend LoanRecord: LoanState = Active
"""


def unraced(findings: list[Finding]) -> list[Finding]:
    """Leaves out the race notes, which a test of another check does not concern."""
    return [finding for finding in findings if finding.kind != "RACE"]


def blocking_kinds(text: str) -> Counter:
    return Counter(finding.kind for finding in check(parse_module(text)) if finding.blocking)


COVERED_MACHINE = """
module covered
external Ext
M : {A, B} init A final {B}
M.Go @Ext {
    M = A => M' = B
    M = B => ignore
}
run reaches_end: M = A -> Go, Go -> M = B
"""


LINKED = "module m\nS : {A, B}\nParent {}\nChild { parent: Parent\nstate: S }\n"

CONFLICTING_RULES = (
    "module m\nS : {On, Off}\nP : {Open, Closed}\nactor X\naction Do\nR {}\n"
    "forbid * Do R: S = Off\npermit X Do R: P = Open\n"
    "forbid * Do R: S = On & P = Closed\n"
)


class SeededHoleTest(unittest.TestCase):
    def test_undefined_key_field(self):
        text = "module m\nA key (missing) { id: Text }"
        self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 1}))

    def test_undefined_field_type(self):
        text = "module m\nA { id: Nowhere }"
        self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 1}))

    def test_duplicate_definition(self):
        text = "module m\nE : {A, B}\nE : {C}"
        self.assertEqual(blocking_kinds(text), Counter({"DUPLICATE": 1}))

    def test_ownerless_transition(self):
        text = "module m\nM : {A, B} init A final {B}\nM.Go {\nM = A => M' = B\nM = B => ignore\n}"
        self.assertEqual(blocking_kinds(text), Counter({"OWNERLESS": 1}))

    def test_uncovered_combination(self):
        text = "module m\nactor X\naction Do\nR {}"
        self.assertEqual(blocking_kinds(text), Counter({"UNCOVERED": 1}))
        self.assertEqual([f.line for f in check(parse_module(text))], [3])
        ruled = "module m\nS : {A, B}\nactor X\naction Do\nR {}\npermit X Do R: S = A"
        self.assertEqual([f.line for f in check(parse_module(ruled))], [6])
        with mock.patch("pdl.checks.worlds", side_effect=static_only):
            self.assertEqual([f.line for f in check(parse_module(ruled))], [6])

    def test_wildcard_covers_every_combination(self):
        text = "module m\nactor X, Y\naction Do\nR {}\npermit * Do R"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_contradiction_between_wildcard_and_specific_rule(self):
        text = "module m\nactor X\naction Do\nR {}\npermit * Do R\nforbid X Do R"
        self.assertEqual(blocking_kinds(text), Counter({"CONTRADICTION": 1}))

    def test_assumption_resolves_a_conditional_contradiction(self):
        self.assertEqual(blocking_kinds(CONFLICTING_RULES), Counter({"CONTRADICTION": 1}))
        resolved = CONFLICTING_RULES + "assume apart: !(S = Off & P = Open)\n"
        self.assertEqual(blocking_kinds(resolved), Counter())

    def test_structure_unknown_blocks_and_value_unknown_does_not(self):
        structure = 'module m\nunknown structure s { source "x" }'
        self.assertEqual(blocking_kinds(structure), Counter({"UNKNOWN_STRUCTURE": 1}))
        value = 'module m\nunknown value v { source "x" provisional "1" verified no }'
        self.assertEqual(blocking_kinds(value), Counter())
        kinds = [finding.kind for finding in check(parse_module(value))]
        self.assertEqual(kinds, ["UNVERIFIED"])

    def test_value_unknown_without_provisional_decision_blocks(self):
        text = 'module m\nunknown value v { source "x" }'
        self.assertEqual(blocking_kinds(text), Counter({"UNKNOWN_VALUE": 1}))

    def test_unknown_without_source_blocks(self):
        text = 'module m\nunknown value v { provisional "1" verified yes }'
        self.assertEqual(blocking_kinds(text), Counter({"MISSING_SOURCE": 1}))

    def test_time_unit_mismatch(self):
        text = (
            "module m\nE passive { submitted_on: Day\nsettled_in: Month }\n"
            "law l: E.submitted_on = E.settled_in"
        )
        self.assertEqual(blocking_kinds(text), Counter({"UNIT_MISMATCH": 1}))

    def test_month_of_converts_a_day_to_a_month(self):
        text = (
            "module m\nE passive { submitted_on: Day\nsettled_in: Month }\n"
            "law l: month_of(E.submitted_on) < E.settled_in"
        )
        self.assertEqual(blocking_kinds(text), Counter())

    def test_action_scope_limits_the_required_combinations(self):
        text = "module m\nactor X, Y\naction Do by (X) on (R)\nR {}\npermit X Do R"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_rule_outside_the_action_scope_is_inapplicable(self):
        text = "module m\nactor X, Y\naction Do by (X) on (R)\nR {}\npermit X Do R\npermit Y Do R"
        self.assertEqual(blocking_kinds(text), Counter({"INAPPLICABLE": 1}))

    def test_action_scope_with_undefined_names(self):
        text = "module m\nactor X\naction Do by (Nobody) on (Nothing)"
        self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 2}))

    def test_term_name_cannot_repeat_an_action_name(self):
        text = "module m\nterm Do\naction Do\ntext { Do why \"x\" }"
        self.assertEqual(blocking_kinds(text), Counter({"DUPLICATE": 1}))

    def test_derived_status_and_screen_pass_when_linked(self):
        text = LINKED + "derive D of Parent from S mixed Mixed\nscreen V of Parent shows D, S, Child.state"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_derived_status_needs_rows_that_link_the_entity_to_the_enum(self):
        text = "module m\nS : {A, B}\nParent {}\nderive D of Parent from S mixed Mixed"
        self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 1}))

    def test_mixed_value_cannot_repeat_an_enum_value(self):
        text = LINKED + "derive D of Parent from S mixed A"
        self.assertEqual(blocking_kinds(text), Counter({"DUPLICATE": 1}))

    def test_screen_cannot_show_undefined_items(self):
        text = LINKED + "screen V of Parent shows Nothing, Child.nothing"
        self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 2}))

    def test_invariant_removes_the_worlds_that_cause_a_contradiction(self):
        self.assertEqual(blocking_kinds(CONFLICTING_RULES), Counter({"CONTRADICTION": 1}))
        ascii_form = CONFLICTING_RULES + "inv I: S = Off => P != Open\n"
        unicode_form = CONFLICTING_RULES + "inv I: S = Off ⇒ P ≠ Open\n"
        self.assertEqual(blocking_kinds(ascii_form), Counter())
        self.assertEqual(blocking_kinds(unicode_form), Counter())

    def test_quantifier_ranges_over_the_values_of_an_enum(self):
        text = CONFLICTING_RULES + "inv I: ∀ s ∈ S : s = Off ⇒ P ∈ {Closed}\n"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_invariant_with_undefined_names_is_reported(self):
        text = "module m\nS : {On, Off}\ninv I: S = Maybe\ninv J: Nothing = On\ninv K: T ∈ {On}"
        self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 3}))

    def test_invariants_that_exclude_every_combination_contradict(self):
        text = "module m\nS : {On, Off}\ninv A: S = On\ninv B: S = Off"
        self.assertEqual(blocking_kinds(text), Counter({"CONTRADICTION": 1}))

    def test_closed_invariant_and_assumption_are_checked(self):
        for statement in ("inv", "assume"):
            text = f"module m\nS : {{On, Off}}\n{statement} bad: all v in S: v = On"
            self.assertEqual(blocking_kinds(text), Counter({"CONTRADICTION": 1}))
        self.assertEqual(blocking_kinds("module m\nS : {On, Off}\ninv good: some v in S: v = On"), Counter())

    def test_invariant_is_rendered_with_symbols(self):
        text = "module m\nS : {On, Off}\nP : {Open, Closed}\ninv I: ∀ s ∈ S : (s = Off ∧ P = Open) ⇒ ¬(P = Closed)\ntext { I why \"x\" }"
        module = parse_module(text)
        document = render(module, check(module))
        self.assertIn("- x\n", document)
        self.assertIn("- I: `∀ s ∈ S : s = Off ∧ P = Open ⇒ ¬(P = Closed)`", document)

    def test_syntax_error_reports_the_line(self):
        with self.assertRaises(PdlSyntaxError) as raised:
            parse_module("module m\nE : A")
        self.assertEqual(raised.exception.line, 2)


INSTANCE_MACHINE = (
    "module m\nactor A\nE key (id) passive { id: Text }\nscope E 2\nFlag : {On, Off}\n"
    "M of E : {Open, Rejected, Done} init Open final {Done}\n"
    "M.Reject @A {\nM = Open => M' = Rejected\nelse reject\n}\n"
)


class MachineTest(unittest.TestCase):
    def test_covered_machine_and_scenario_pass(self):
        self.assertEqual(blocking_kinds(COVERED_MACHINE), Counter())

    def test_a_named_condition_that_reads_the_machine_through_this_reads_the_source_state(self):
        text = INSTANCE_MACHINE + (
            "pred revivable(r): !(r.M = Rejected & Flag = On)\n"
            "M.Approve @A {\nM in {Open, Rejected} & revivable(this) => M' = Done\nM = Rejected & Flag = On => reject\n}\n"
        )
        self.assertEqual(blocking_kinds(text), Counter())
        approve = [t for t in parse_module(text).machines[0].transitions if t.event == "Approve"]
        self.assertEqual([(t.source, t.conditions) for t in approve], [("Open", []), ("Rejected", [Not(Atom("Flag", "=", "On"))])])

    def test_a_guard_reads_the_machine_by_its_name_inside_parentheses(self):
        text = INSTANCE_MACHINE + "M.Approve @A {\n(M = Open | Flag = On) & M != Done => M' = Done\nelse reject\n}\n"
        self.assertEqual(blocking_kinds(text), Counter())
        approve = [(t.source, t.conditions) for t in parse_module(text).machines[0].transitions if t.event == "Approve"]
        self.assertEqual(approve, [("Open", []), ("Rejected", [Atom("Flag", "=", "On")])])
        change = INSTANCE_MACHINE + "M.Close @A {\nM = Open => all e in E: M = Open & e != this => e.M' = Done\nelse reject\n}\n"
        self.assertEqual(blocking_kinds(change)["UNDEFINED"], 0)

    def test_unreachable_trap_and_unhandled_states(self):
        text = (
            "module m\nexternal Ext\nM : {A, B, C, D} init A final {B}\n"
            "M.Go @Ext {\nM = A => M' = B\nM = C => M' = D\nM = B => ignore\nM = D => ignore\n}"
        )
        self.assertEqual(blocking_kinds(text), Counter({"UNREACHABLE": 2, "TRAP": 2}))

    def test_unhandled_event_in_a_state(self):
        text = (
            "module m\nexternal Ext\nM : {A, B} init A final {B}\n"
            "M.Go @Ext {\nM = A => M' = B\nM = B => ignore\n}\nM.Stop {\n}"
        )
        self.assertEqual(blocking_kinds(text), Counter({"UNHANDLED": 1}))

    def test_a_final_state_rejects_the_events_it_does_not_handle(self):
        text = "module m\nexternal Ext\nM : {A, B} init A final {B}\nM.Go @Ext {\nM = A => M' = B\n}"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_a_machine_default_covers_every_event_without_an_else(self):
        base = (
            "module m\nexternal Ext\nM : {A, B, C} init A final {C}%s\n"
            "M.Go @Ext {\nM = A => M' = B\n}\nM.Finish @Ext {\nM = B => M' = C\nM = A => ignore\n}\n"
            "M.Skip @Ext {\nM = A => M' = C\nelse ignore\n}\n"
        )
        self.assertEqual(blocking_kinds(base % ""), Counter({"UNHANDLED": 1}))
        self.assertEqual(blocking_kinds(base % " else reject"), Counter())
        handlings = parse_module(base % " else reject").machines[0].handlings
        self.assertEqual(
            sorted((h.event, h.state, h.kind) for h in handlings),
            [("Finish", "*", "reject"), ("Finish", "A", "ignore"), ("Go", "*", "reject"), ("Skip", "*", "ignore")],
        )

    def test_two_targets_for_the_same_event_contradict(self):
        text = (
            "module m\nexternal Ext\nM : {A, B, C} init A final {B, C}\n"
            "M.Go @Ext {\nM = A => M' = B\nM = A => M' = C\nM = B => ignore\nM = C => ignore\n}"
        )
        self.assertEqual(blocking_kinds(text), Counter({"CONTRADICTION": 1}))

    def test_scenario_that_ends_elsewhere_fails(self):
        text = COVERED_MACHINE.replace("Go, Go -> M = B", "Go, Go -> M = A")
        self.assertEqual(blocking_kinds(text), Counter({"SCENARIO_FAILED": 1}))

    def test_scenario_through_a_missing_transition_fails(self):
        text = COVERED_MACHINE.replace("Go, Go -> M = B", "Go, Go, Go -> M = B").replace("M = B => ignore", "M = B => reject")
        self.assertEqual(blocking_kinds(text), Counter({"SCENARIO_FAILED": 1}))

    def test_scenario_with_an_undefined_event_or_state(self):
        for run in ("Go, Jump -> M = B", "Go, Go -> M = Z"):
            text = COVERED_MACHINE.replace("Go, Go -> M = B", run)
            self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 1}), msg=run)

    def test_a_guard_can_name_its_source_states_with_or_and_not(self):
        base = (
            "module m\nactor U\nB : {R, K, X} init R final {X}\n"
            "B.Hold @U {\nB = R => B' = K\nelse reject\n}\nB.Cancel @U {\n%s => B' = X\nelse reject\n}\n"
        )
        for guard in ("B = R | B = K", "!(B = X)", "B in {R, K} & !(B = X)"):
            module = parse_module(base % guard)
            self.assertEqual(blocking_kinds(base % guard), Counter(), msg=guard)
            cancels = sorted(t.source for t in module.machines[0].transitions if t.event == "Cancel")
            self.assertEqual(cancels, ["K", "R"], msg=guard)
        self.assertGreater(blocking_kinds(base % "B = R | B = Typo")["UNDEFINED"], 0)


GUARDED = (
    "module m\nG : {On, Off}\nexternal Ext, Other\n"
    "M : {A, B, C} init A final {B, C}\nM.Go @Ext {\n"
    "M = A & G = On => M' = B\n"
    "M = A & G = Off => M' = C\n"
    "M = B => ignore\nM = C => ignore\n}\n"
)


class ExtensionTest(unittest.TestCase):
    def test_value_sets_and_negation_in_rule_conditions(self):
        base = "module m\nS : {A, B, C}\nactor X\naction Do\nR {}\n"
        covered = base + "permit X Do R: S in {A, B}\nforbid X Do R: S != A & S != B\n"
        self.assertEqual(blocking_kinds(covered), Counter())
        overlapping = base + "permit X Do R: S in {A, B}\nforbid X Do R: S != A\n"
        self.assertEqual(blocking_kinds(overlapping), Counter({"CONTRADICTION": 1}))

    def test_condition_values_must_belong_to_the_enum(self):
        text = "module m\nS : {A, B}\nactor X\naction Do\nR {}\npermit X Do R: S in {A, Z}"
        self.assertIn("UNDEFINED", blocking_kinds(text))

    def test_guards_that_cover_every_case_pass(self):
        self.assertEqual(blocking_kinds(GUARDED), Counter())

    def test_a_missing_guard_branch_is_reported(self):
        text = GUARDED.replace("M = A & G = Off => M' = C\n", "")
        self.assertEqual(blocking_kinds(text), Counter({"UNCOVERED": 1, "UNREACHABLE": 1}))

    def test_overlapping_guards_with_different_targets_contradict(self):
        text = GUARDED.replace("G = Off =>", "G in {On, Off} =>")
        self.assertEqual(blocking_kinds(text), Counter({"CONTRADICTION": 1}))

    def test_an_explicit_handling_covers_the_other_guard_branch(self):
        text = GUARDED.replace("M = A & G = Off => M' = C\n", "M = A => ignore\n")
        self.assertEqual(blocking_kinds(text), Counter({"UNREACHABLE": 1}))

    def test_scenario_uses_the_given_values_to_pick_a_guard(self):
        passing = GUARDED + "run s: M = A & G = Off -> Go -> M = C\n"
        self.assertEqual(blocking_kinds(passing), Counter())
        failing = GUARDED + "run s: M = A & G = Off -> Go -> M = B\n"
        self.assertEqual(blocking_kinds(failing), Counter({"SCENARIO_FAILED": 1}))

    def test_cyclic_machine_needs_no_terminal_state(self):
        text = "module m\nexternal Ext\nM : {A, B} init A cyclic\nM.Go @Ext {\nM = A => M' = B\nM = B => M' = A\n}"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_cyclic_machine_reports_a_state_that_cannot_return(self):
        text = (
            "module m\nexternal Ext\nM : {A, B, C} init A cyclic\n"
            "M.Go @Ext {\nM = A => M' = B\nM = B => M' = A\nM = C => reject\n}"
        )
        counts = blocking_kinds(text)
        self.assertEqual(counts["TRAP"], 1)
        self.assertEqual(counts["UNREACHABLE"], 1)

    def test_machine_without_terminal_and_not_cyclic_is_reported(self):
        text = "module m\nexternal Ext\nM : {A} init A\nM.Go {\nM = A => ignore\n}"
        self.assertEqual(blocking_kinds(text), Counter({"MISSING": 1}))

    def test_a_transition_can_name_several_actors(self):
        ok = GUARDED.replace("G = On => M' = B", "G = On => M' = B @Ext, Other")
        self.assertEqual(blocking_kinds(ok), Counter())
        bad = GUARDED.replace("G = On => M' = B", "G = On => M' = B @Ext, Nobody")
        self.assertEqual(blocking_kinds(bad), Counter({"UNDEFINED": 1}))

    def test_several_assumptions_on_one_line(self):
        unknowns = 'unknown value a { provisional "1" source "s" verified no }\nunknown value b { provisional "2" source "s" verified no }\n'
        base = "module m\nactor X\naction Do\nR {}\n" + unknowns
        ok = base + "permit X Do R assuming a, b\n"
        kinds = [f.kind for f in check(parse_module(ok))]
        self.assertNotIn("UNREFERENCED", kinds)
        self.assertEqual(blocking_kinds(ok), Counter())
        bad = base + "permit X Do R assuming a, c\n"
        self.assertEqual(blocking_kinds(bad), Counter({"UNDEFINED": 1}))

    def test_unreferenced_value_unknown_is_a_note_of_the_definition_and_not_a_hole(self):
        text = 'module m\nunknown value a { provisional "1" source "s" verified %s }'
        verified = parse_module(text % "yes")
        self.assertEqual(check(verified), [])
        findings = compare([(Path("m.pdl"), verified)])
        self.assertEqual(
            [(f.kind, f.blocking, f.key, f.message) for f in findings],
            [("UNREFERENCED", False, "UNREFERENCED:a", "unknown a is not assumed by any statement, clause, or screen of the product definition")],
        )
        unverified = parse_module(text % "no")
        self.assertEqual([(f.kind, f.message, f.level) for f in check(unverified)], [("UNVERIFIED", "a is provisional and unverified", "confirmed")])
        self.assertEqual(compare([(Path("m.pdl"), unverified)]), [])
        structure = parse_module('module m\nunknown structure a { source "s" }')
        self.assertEqual(compare([(Path("m.pdl"), structure)]), [])

    def test_a_formula_statement_names_the_unknowns_it_assumes(self):
        unknown = 'unknown value a { label "기준" provisional "1" source "s" verified no }\n'
        for statement in (
            "inv stays: M = B => S = On assuming %s",
            "assume given: S = On assuming %s",
            "prop ends: reachable M = B assuming %s",
            "fair M.F assuming %s",
        ):
            text = GUARDED_IGNORE + unknown + statement % "a" + "\n"
            module = parse_module(text)
            findings = check(module)
            self.assertNotIn("UNREFERENCED", [f.kind for f in findings], statement)
            self.assertIn("(가정: 기준)", render(module, findings), statement)
            self.assertEqual(to_text(parse_module(to_text(module))), to_text(module), statement)
            undeclared = GUARDED_IGNORE + statement % "z" + "\n"
            self.assertIn("UNDEFINED", blocking_kinds(undeclared), statement)

    def test_every_assuming_list_names_a_declared_unknown(self):
        base = "module m\nB {\nday: Day\n}\nL {\nbill: B\namount: Money\n}\n"
        for statement in (
            "law later: B.day <= next(B.day) assuming z",
            "screen Bills of B shows B.day assuming z",
            "derive Total of B : Money from L.amount assuming z",
        ):
            messages = [f.message for f in check(parse_module(base + statement + "\n")) if f.kind == "UNDEFINED"]
            self.assertTrue(any("assumption z of" in message for message in messages), statement)

    def test_handling_can_carry_an_assumption_and_a_rationale(self):
        text = GUARDED.replace("M = B => ignore\n", "M = B => ignore assuming a as waits\n") + (
            'unknown value a { provisional "1" source "s" verified no }\ntext { M.Go.waits why "b" }\n'
        )
        module = parse_module(text)
        self.assertEqual(blocking_kinds(text), Counter())
        document = render(module, check(module))
        self.assertIn("'B' 상태에서", document.replace("'B' + 'Go'", "'B' 상태에서"))
        self.assertIn("  - 근거: b", document)

    def test_nullable_and_list_field_types(self):
        ok = "module m\nS : {A, B}\nE passive { a: Text?\nb: list S\nc: Decimal\nd: Money?\ne: Duration }"
        self.assertEqual(blocking_kinds(ok), Counter())
        bad = "module m\nE passive { a: list Nowhere }"
        self.assertEqual(blocking_kinds(bad), Counter({"UNDEFINED": 1}))

    def test_nullable_time_field_still_works_in_a_law(self):
        text = "module m\nE passive { a: Month?\nb: Month }\nlaw l: E.b = next(E.a)"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_guard_condition_is_rendered_in_the_flow(self):
        text = GUARDED + 'text {\nG "스위치"\nG.On "켜짐"\nG.Off "꺼짐"\n}\n'
        module = parse_module(text)
        document = render(module, check(module))
        self.assertIn("'A' 상태에서 스위치가 '켜짐'일 때 'Go'가 일어나면 'B' 상태가 된다.", document)

    def test_draft_build_lists_the_holes_in_a_separate_file(self):
        import tempfile
        from pathlib import Path as TempPath

        from pdl.cli import build_file

        with tempfile.TemporaryDirectory() as directory:
            root = TempPath(directory)
            source = root / "small_library.pdl"
            source.write_text(UNCOVERED_LIBRARY, encoding="utf-8")
            output = root / "build"
            self.assertFalse(build_file(source, output, "ko"))
            self.assertFalse(output.exists())
            self.assertFalse(build_file(source, output, "ko", draft=True))
            draft = (output / "small_library.draft.md").read_text(encoding="utf-8")
            self.assertIn("## 초안", draft)
            self.assertIn("UNCOVERED", draft)

    def test_draft_build_never_crashes_on_any_module(self):
        import tempfile
        from pathlib import Path as TempPath

        from pdl.cli import build_file

        with tempfile.TemporaryDirectory() as directory:
            root = TempPath(directory)
            for number, text in enumerate((LIBRARY, UNCOVERED_LIBRARY, GUARDED_IGNORE, COUNTER_MACHINE, CROSS_MACHINES)):
                source = root / f"module{number}.pdl"
                source.write_text(text, encoding="utf-8")
                build_file(source, root / "build", "ko", draft=True)


COUNTER_MACHINE = (
    "module m\nexternal Ext\n"
    "M : {A, B} init A final {B}\nM.Streak : 0..2\n"
    "M.Loss @Ext {\nM = A & Streak in {0, 1} => Streak' = Streak + 1\nM = A & Streak = 2 => M' = B\nM = B => ignore\n}\n"
    "M.Win @Ext {\nM = A => Streak' = 0\nM = B => ignore\n}\n"
    "run three_losses: M = A -> Loss, Loss, Loss -> M = B\n"
)

CROSS_MACHINES = (
    "module m\nexternal Ext\n"
    "P : {Ok, Bad} init Ok final {Bad}\nP.Fail @Ext {\nP = Ok => P' = Bad\nP = Bad => ignore\n}\n"
    "T : {Open, Done} init Open final {Done}\nT.Finish @Ext {\nT = Open => T' = Done\nT = Done => ignore\n}\n"
    "inv done_needs_ok: T = Done => P = Ok\n"
)


class CapabilityTest(unittest.TestCase):
    def test_stored_texts_must_be_unique_within_an_enum(self):
        ok = 'module m\nA : {X, Y}\ntext {\nA.X "엑스" stored "엑스값"\nA.Y stored "와이값"\n}'
        self.assertEqual(blocking_kinds(ok), Counter())
        clash = 'module m\nA : {X, Y}\ntext {\nA.X stored "같은값"\nA.Y stored "같은값"\n}'
        self.assertEqual(blocking_kinds(clash), Counter({"DUPLICATE": 1}))

    def test_stored_text_is_shown_next_to_the_value(self):
        module = parse_module('module m\nA : {X, Y}\ntext { A.X "엑스" stored "엑스값" }')
        document = render(module, check(module))
        self.assertIn("X (엑스) [저장값: 엑스값], Y", document)

    def test_a_repeated_enum_value_is_reported(self):
        self.assertEqual(blocking_kinds("module m\nA : {X, X}"), Counter({"DUPLICATE": 1}))

    def test_import_brings_in_shared_definitions(self):
        import tempfile
        from pathlib import Path as TempPath

        with tempfile.TemporaryDirectory() as directory:
            root = TempPath(directory)
            (root / "common.pdl").write_text("module common\nS : {On, Off}\nactor X\n", encoding="utf-8")
            text = 'module m\nimport "common.pdl"\naction Do\nR {}\nforbid X Do R: S = Off\npermit X Do R: S = On\n'
            module = parse_module(text, root / "main.pdl")
            self.assertEqual([f for f in check(module) if f.blocking], [])

    def test_an_imported_unknown_is_reported_where_it_is_assumed(self):
        import tempfile
        from pathlib import Path as TempPath

        with tempfile.TemporaryDirectory() as directory:
            root = TempPath(directory)
            common = 'module common\nunknown value a { provisional "1" source "s" verified no }\nunknown structure b { source "s" }\n'
            (root / "common.pdl").write_text(common, encoding="utf-8")
            base = 'module m\nimport "common.pdl"\nactor X\naction Do\nR {}\n'
            silent = parse_module(base + "permit X Do R\n", root / "m.pdl")
            self.assertEqual(check(silent), [])
            assuming = parse_module(base + "permit X Do R assuming a, b\n", root / "m.pdl")
            located = [(f.kind, f.path, f.line) for f in check(assuming)]
            shared = root.resolve() / "common.pdl"
            self.assertEqual(located, [("UNVERIFIED", shared, 2), ("UNKNOWN_STRUCTURE", shared, 3)])
            own = [f.kind for f in check(parse_module(common, root / "common.pdl"))]
            self.assertEqual(sorted(own), ["UNKNOWN_STRUCTURE", "UNVERIFIED"])
            self.assertEqual(blocking_kinds(base.replace("import", "#") + "permit X Do R assuming a\n")["UNDEFINED"], 1)
            twice = parse_module('module m\nimport "common.pdl"\nunknown structure b { source "t" }\n', root / "m.pdl")
            self.assertIn("DUPLICATE", [f.kind for f in check(twice)])

    def test_a_file_imported_twice_is_merged_once(self):
        import tempfile
        from pathlib import Path as TempPath

        with tempfile.TemporaryDirectory() as directory:
            root = TempPath(directory)
            (root / "d.pdl").write_text("module d\nS : {On, Off}\n", encoding="utf-8")
            (root / "b.pdl").write_text('module b\nimport "d.pdl"\n', encoding="utf-8")
            (root / "c.pdl").write_text('module c\nimport "d.pdl"\n', encoding="utf-8")
            module = parse_module('module a\nimport "b.pdl"\nimport "c.pdl"\n', root / "a.pdl")
            self.assertEqual([f for f in check(module) if f.blocking], [])
            self.assertEqual(len(module.enums), 1)

    def test_import_problems_are_syntax_errors(self):
        import tempfile
        from pathlib import Path as TempPath

        with self.assertRaises(PdlSyntaxError):
            parse_module('module m\nimport "x.pdl"')
        with tempfile.TemporaryDirectory() as directory:
            root = TempPath(directory)
            with self.assertRaises(PdlSyntaxError):
                parse_module('module m\nimport "missing.pdl"', root / "m.pdl")
            (root / "a.pdl").write_text('module a\nimport "b.pdl"\n', encoding="utf-8")
            (root / "b.pdl").write_text('module b\nimport "a.pdl"\n', encoding="utf-8")
            with self.assertRaises(PdlSyntaxError):
                parse_module((root / "a.pdl").read_text(encoding="utf-8"), root / "a.pdl")

    def test_a_problem_in_an_imported_file_names_that_file_and_its_line(self):
        import tempfile

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "common.pdl").write_text("module common\n\nactor X\naction Do\n", encoding="utf-8")
            (root / "broken.pdl").write_text("module broken\n\nS : {On\n", encoding="utf-8")
            module = parse_module('module m\nimport "common.pdl"\nR {}\n', root / "m.pdl")
            findings = check(module)
            self.assertEqual(
                [(f.kind, f.path, f.line) for f in findings], [("UNCOVERED", (root / "common.pdl").resolve(), 4)]
            )
            with self.assertRaises(PdlSyntaxError) as raised:
                parse_module('module m\nimport "broken.pdl"\n', root / "m.pdl")
            self.assertEqual((raised.exception.path, raised.exception.line), ((root / "broken.pdl").resolve(), 3))

    def test_an_importing_module_labels_an_imported_name(self):
        import tempfile

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "common.pdl").write_text('module common\nactor Customer\ntext { Customer "고객" }\n', encoding="utf-8")
            module = parse_module('module m\nimport "common.pdl"\ntext { Customer "손님" }\n', root / "m.pdl")
            self.assertEqual([declaration.label for declaration in module.declarations], ["손님"])
            (root / "binary.pdl").write_bytes(b"module binary\n\xff\n")
            with self.assertRaises(PdlSyntaxError):
                parse_module('module m\nimport "binary.pdl"\n', root / "m.pdl")

    def test_imported_definition_that_clashes_is_a_duplicate(self):
        import tempfile
        from pathlib import Path as TempPath

        with tempfile.TemporaryDirectory() as directory:
            root = TempPath(directory)
            (root / "common.pdl").write_text("module common\nS : {On, Off}\n", encoding="utf-8")
            module = parse_module('module m\nimport "common.pdl"\nS : {A, B}\n', root / "m.pdl")
            findings = [f for f in check(module) if f.blocking]
            self.assertEqual([f.kind for f in findings], ["DUPLICATE"])
            self.assertIn("(line 3 and line 2 of common.pdl)", findings[0].message)

    def test_a_counter_with_matching_guards_passes_and_the_scenario_counts(self):
        self.assertEqual(blocking_kinds(COUNTER_MACHINE), Counter())

    def test_a_counter_guard_gap_is_reported(self):
        text = COUNTER_MACHINE.replace("Streak = 2 => M' = B", "Streak = 1 => M' = B")
        counts = blocking_kinds(text)
        self.assertEqual(counts["UNCOVERED"], 1)
        self.assertEqual(counts["CONTRADICTION"], 1)

    def test_a_counter_that_can_exceed_its_maximum_is_reported(self):
        text = "module m\nexternal Ext\nM : {A} init A final {A}\nM.C : 0..1\nM.Go @Ext {\nM = A => C' = C + 1\n}"
        self.assertEqual(blocking_kinds(text), Counter({"OVERFLOW": 1}))

    def test_effects_must_name_a_counter_and_stay_in_range(self):
        text = COUNTER_MACHINE.replace("Streak' = 0", "Missing' = 0").replace("Streak' = Streak + 1", "Streak' = 9")
        self.assertEqual(blocking_kinds(text)["UNDEFINED"], 2)

    def test_counter_and_time_limit_are_rendered(self):
        text = COUNTER_MACHINE.replace("Streak' = 0", "Streak' = 0 as reset") + 'text { M.Win.reset after "60초" }\n'
        module = parse_module(text)
        document = render(module, check(module))
        self.assertIn("- 카운터: Streak (0 ~ 2)", document)
        self.assertIn("(제한 시간: 60초)", document)
        self.assertIn("(카운터: Streak 0(으)로 되돌림)", document)
        self.assertIn("(카운터: Streak +1)", document)

    def test_a_task_cannot_finish_while_a_photo_has_failed(self):
        findings = [f for f in check(parse_module(CROSS_MACHINES)) if f.blocking]
        self.assertEqual([f.kind for f in findings], ["INVARIANT_VIOLATED"])
        self.assertIn("P: Fail -> T: Finish", findings[0].message)

    def test_a_guard_on_another_machine_keeps_the_invariant(self):
        text = CROSS_MACHINES.replace(
            "T = Open => T' = Done\n", "T = Open & P = Ok => T' = Done\nT = Open => ignore\n"
        ).replace("P = Ok => P' = Bad\n", "P = Ok & T = Open => P' = Bad\nP = Ok => ignore\n")
        self.assertEqual(blocking_kinds(text), Counter({"TRAP": 2}))

    def test_a_state_that_a_guard_makes_unreachable_is_reported(self):
        text = (
            "module m\nexternal Ext\n"
            "P : {Ok, Bad} init Ok final {Bad}\nP.Fail @Ext {\nP = Ok => P' = Ok\nP = Bad => ignore\n}\n"
            "T : {Open, Done} init Open final {Done}\n"
            "T.Finish @Ext {\nT = Open & P = Bad => T' = Done\nT = Open => ignore\nT = Done => ignore\n}\n"
        )
        counts = blocking_kinds(text)
        self.assertEqual(counts["UNREACHABLE"], 2)
        self.assertEqual(counts["TRAP"], 1)


GUARDED_IGNORE = (
    "module m\nexternal Ext\nS : {On, Off}\n"
    "M : {A, B} init A final {B}\n"
    "M.E @Ext {\nM = A & S = On => M' = B\nM = A & S = Off => ignore\nM = B => ignore\n}\n"
    "M.F @Ext {\nM = A => M' = B\nM = B => ignore\n}\n"
    "run skipped: M = A & S = Off -> E, F -> M = B\n"
)


class GuardedHandlingTest(unittest.TestCase):
    def test_a_guarded_ignore_covers_the_other_world(self):
        self.assertEqual(blocking_kinds(GUARDED_IGNORE), Counter())

    def test_a_world_without_transition_or_handling_is_uncovered(self):
        text = GUARDED_IGNORE.replace("S : {On, Off}", "S : {On, Off, Hold}")
        self.assertEqual(blocking_kinds(text), Counter({"UNCOVERED": 1}))

    def test_a_guarded_ignore_that_overlaps_a_transition_is_a_contradiction(self):
        text = GUARDED_IGNORE.replace("S = Off => ignore", "S in {On, Off} => ignore")
        self.assertEqual(blocking_kinds(text), Counter({"CONTRADICTION": 1}))

    def test_a_guarded_ignore_beside_an_unconditional_transition_is_a_contradiction(self):
        text = GUARDED_IGNORE.replace("M = A & S = On => M' = B", "M = A => M' = B")
        self.assertEqual(blocking_kinds(text), Counter({"CONTRADICTION": 1}))

    def test_a_scenario_skips_an_event_only_in_the_guarded_world(self):
        text = GUARDED_IGNORE.replace("S : {On, Off}", "S : {On, Off, Hold}").replace("M = A & S = Off ->", "M = A & S = Hold ->")
        self.assertEqual(blocking_kinds(text), Counter({"UNCOVERED": 1, "SCENARIO_FAILED": 1}))

    def test_the_guard_is_rendered_beside_the_handling(self):
        module = parse_module(GUARDED_IGNORE)
        self.assertIn("'A' + 'E': ignored (when S is Off)", render(module, check(module), "en"))
        self.assertIn("'A' + 'E': 무시한다 (S가 'Off'일 때)", render(module, check(module), "ko"))


GUARDED_PAIR = CROSS_MACHINES.replace(
    "T = Open => T' = Done\n", "T = Open & P = Ok => T' = Done\nT = Open => ignore\n"
).replace("P = Ok => P' = Bad\n", "P = Ok & T = Open => P' = Bad\nP = Ok => ignore\n")


class JointScenarioTest(unittest.TestCase):
    def kinds(self, run: str) -> Counter:
        return blocking_kinds(GUARDED_PAIR + run + "\n")

    def test_events_on_two_machines_follow_each_others_guards(self):
        self.assertEqual(self.kinds("run s: P = Ok & T = Open -> P.Fail, T.Finish -> P = Bad & T = Open"), Counter({"TRAP": 2}))
        self.assertEqual(self.kinds("run s: P = Ok & T = Open -> T.Finish, P.Fail -> P = Ok & T = Done"), Counter({"TRAP": 2}))

    def test_a_wrong_end_state_fails_the_scenario(self):
        text = "run s: P = Bad & T = Open -> T.Finish -> P = Bad & T = Done"
        self.assertEqual(self.kinds(text), Counter({"TRAP": 2, "SCENARIO_FAILED": 1}))

    def test_unknown_machines_states_and_events_are_undefined(self):
        self.assertEqual(self.kinds("run s: Q = Ok -> Q.Fail -> Q = Ok")["UNDEFINED"], 1)
        self.assertEqual(self.kinds("run s: P = Ok -> P.Nope -> P = Ok")["UNDEFINED"], 1)
        self.assertEqual(self.kinds("run s: P = Ok -> T.Finish -> P = Ok")["UNDEFINED"], 1)

    def test_the_joint_scenario_is_rendered(self):
        module = parse_module(GUARDED_PAIR + "run s: P = Ok & T = Open -> P.Fail -> P = Bad\n")
        document = render(module, check(module), "en")
        self.assertIn("- Start: P = Ok, T = Open", document)
        self.assertIn("- Event sequence: P: Fail", document)


FLAGGED = (
    "module m\nexternal Ext\nFlag : {On, Off}\n"
    "M : {A, B} init A final {B}\n"
    "M.Go @Ext {\nM = A & Flag = On => M' = B\nM = A => reject\nM = B => reject\n}\n"
)


MANY_INPUTS = (
    "module m\nactor A\nPick : {Yes, No}\nGrade : {G1, G2, G3, G4}\n"
    + "".join(f"F{number} : {{G1, G2, G3, G4}}\n" for number in range(1, 8))
    + "E key (id) passive {\nid: Text\npick: Pick\nmarked: Pick var init No\n}\nscope E 2\n"
    "S of E : {Idle, Done, Other} init Idle final {Done, Other}\n"
    "S.Mark @A {\nS = Idle => S' = Other & this.marked' = Yes\nelse reject\n}\n"
    "event Go @A {\n(some e in E: e.pick = Yes) & (all e in E: e.pick = Yes => e.S = Idle)"
    + "".join(f" & F{number} != G4" for number in range(1, 8))
    + " => all e in E: e.pick = Yes => e.S' = Done\nelse reject\n}\n"
    "inv done_unmarked: all e in E: e.S = Done => e.marked = No\n"
)


class SystemSemanticsTest(unittest.TestCase):
    def test_a_clause_with_too_many_combinations_to_enumerate_keeps_its_guard(self):
        self.assertEqual(Counter(f.kind for f in unraced(check(parse_module(MANY_INPUTS)))), Counter())
        broken = MANY_INPUTS.replace("(all e in E: e.pick = Yes => e.S = Idle)", "(all e in E: e.pick = Yes => e.S != Done)")
        [finding] = unraced(check(parse_module(broken)))
        self.assertEqual(finding.kind, "INVARIANT_VIOLATED")
        self.assertIn("E1.S: Mark -> Go", finding.message)

    def test_the_combinations_of_a_clause_leave_out_the_values_of_the_configuration(self):
        text = MANY_INPUTS.replace("inv done_unmarked", "assume calm: all e in E: e.S = Done => F1 != G3\ninv done_unmarked")
        module, _ = expand(parse_module(text))
        index = Index(module)
        fixed = {"E1.S", "E2.S", "E1.marked", "E2.marked"}
        combinations, joint = open_worlds(index, {"F1"}, fixed)
        assert combinations is not None
        self.assertEqual(len(combinations), 4)
        self.assertEqual(set(combinations[0]), {"F1"})
        self.assertEqual(joint, [formula for formula, _ in index.invariant_terms])

    def test_findings_follow_the_declared_state_order(self):
        text = (
            "module m\nexternal Ext\nFlag : {On, Off}\n"
            "M : {S1, S2, S3, S4, S5, S6} init S1 final {S6}\n"
            "M.Go @Ext {\nM = S1 => M' = S2\nM = S2 => M' = S3\nM = S3 => M' = S4\n"
            "M = S4 => M' = S5\nM = S5 => M' = S6\nM = S6 => reject\n}\n"
            "M.Ping {\nFlag = On => ignore\n}\n"
        )
        states = [f.message.split()[0] for f in check(parse_module(text)) if f.kind == "UNCOVERED"]
        self.assertEqual(states, ["S1", "S2", "S3", "S4", "S5", "S6"])

    def test_transitions_that_change_a_counter_differently_contradict(self):
        machine = (
            "module m\nexternal Ext\n"
            "M : {A, B} init A final {B}\nM.N : 0..3\n"
            "M.Go @Ext {\nM = A => M' = B\nM = B => reject\n}\n"
            "M.Inc @Ext {\n%s\nM = B => reject\n}\n"
        )
        guarded = "M = A & N = 0 => N' = N + 1\nM = A & N = 0 => N' = N + 3\nM = A => reject"
        self.assertEqual(blocking_kinds(machine % guarded), Counter({"CONTRADICTION": 1}))
        unguarded = "M = A => N' = 1\nM = A => N' = 2"
        self.assertEqual(blocking_kinds(machine % unguarded), Counter({"CONTRADICTION": 1}))
        same = "M = A => N' = 1\nM = A => N' = 1"
        self.assertEqual(blocking_kinds(machine % same), Counter())

    def test_a_state_that_a_guard_keeps_from_finishing_is_a_trap(self):
        text = (
            "module m\nexternal Ext\n"
            "M : {A, B, C} init A final {C}\nM.N : 0..1\n"
            "M.Go @Ext {\nM = A => M' = B\nM = B & N = 1 => M' = C\nM = B => reject\nM = C => reject\n}\n"
            "M.Skip @Ext {\nM = A => M' = C\nM = B => reject\nM = C => reject\n}\n"
        )
        findings = [f for f in check(parse_module(text)) if f.blocking]
        self.assertEqual([f.kind for f in findings], ["TRAP"])
        self.assertIn("state B of M cannot reach a terminal state", findings[0].message)
        self.assertIn("after: M: Go", findings[0].message)

    def test_a_transition_must_keep_an_invariant_that_reads_an_enum(self):
        findings = [f for f in check(parse_module(FLAGGED + "inv i: Flag = On => M = A\n")) if f.blocking]
        self.assertEqual([f.kind for f in findings], ["INVARIANT_VIOLATED"])
        self.assertIn("after: M: Go (Flag=On, M=B)", findings[0].message)

    def test_a_violated_invariant_is_reported_at_its_own_line(self):
        text = CROSS_MACHINES.replace("inv done_needs_ok", "inv always_true: P = Ok | P = Bad\ninv done_needs_ok")
        findings = [f for f in check(parse_module(text)) if f.kind == "INVARIANT_VIOLATED"]
        self.assertEqual([f.line for f in findings], [text.splitlines().index("inv done_needs_ok: T = Done => P = Ok") + 1])
        self.assertIn("invariant done_needs_ok ", findings[0].message)
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            solved = [f for f in check(parse_module(text)) if f.kind == "INVARIANT_VIOLATED"]
        self.assertEqual([f.line for f in solved], [f.line for f in findings])

    def test_a_guard_that_keeps_the_enum_invariant_passes(self):
        self.assertEqual(blocking_kinds(FLAGGED + "inv i: M = B => Flag = On\n"), Counter())

    def test_an_invariant_removes_the_enum_values_that_enable_a_transition(self):
        counts = blocking_kinds(FLAGGED + "inv i: M = A => Flag = Off\n")
        self.assertEqual(counts["UNREACHABLE"], 1)
        self.assertEqual(counts["INVARIANT_VIOLATED"], 0)

    def test_invariants_that_no_enum_value_satisfies_at_the_start_are_reported(self):
        text = FLAGGED + "inv i: M = A => Flag = On\ninv j: M = A => Flag = Off\n"
        messages = [f.message for f in check(parse_module(text)) if f.kind == "INVARIANT_VIOLATED"]
        self.assertEqual(len(messages), 1)
        self.assertIn("at the start", messages[0])


FREE_PAIR = CROSS_MACHINES.replace("inv done_needs_ok: T = Done => P = Ok\n", "")


class FormulaTest(unittest.TestCase):
    def test_a_rule_condition_takes_a_full_formula(self):
        base = "module m\nS : {A, B, C}\nactor X\naction Do\nR {}\n"
        covered = base + "permit X Do R: S = A | S = B\nforbid X Do R: !(S = A | S = B)\n"
        self.assertEqual(blocking_kinds(covered), Counter())
        gap = base + "permit X Do R: S = A | S = B\n"
        self.assertEqual(blocking_kinds(gap), Counter({"UNCOVERED": 1}))

    def test_a_guard_takes_a_full_formula(self):
        text = GUARDED.replace("G : {On, Off}", "G : {On, Off, Hold}").replace("G = Off =>", "(G = Off | G = Hold) =>")
        self.assertEqual(blocking_kinds(text), Counter())
        overlapping = text.replace("G = On =>", "!(G = Off) =>")
        self.assertEqual(blocking_kinds(overlapping), Counter({"CONTRADICTION": 1}))

    def test_a_formula_guard_is_rendered_as_a_formula(self):
        module = parse_module(GUARDED.replace("G = Off =>", "(G = Off | G = On => G = Off) =>"))
        self.assertIn("when `G = Off ∨ G = On ⇒ G = Off` holds", render(module, check(module), "en"))
        self.assertIn("`G = 'Off' ∨ G = 'On' ⇒ G = 'Off'` 조건이 성립할 때", render(module, check(module), "ko"))

    def test_some_ranges_over_the_same_sets_as_all(self):
        base = "module m\nactor U\nD : {P, Q} init P final {Q}\nD.Go @U {\nD = P => D' = Q\nelse reject\n}\nconst c : 1..2\n"
        for body in ("inv a: some s in D: s = Q", "inv b: some n in c: n = 2", "inv d: all s in D: s = P | s = Q"):
            self.assertEqual(blocking_kinds(base + body), Counter(), msg=body)
        for body in ("inv a: some s in D: s = Typo", "inv b: some n in c: n = 3", "inv e: some s in D: s in {Q, Typo}"):
            self.assertEqual(blocking_kinds(base + body), Counter({"UNDEFINED": 1}), msg=body)

    def test_a_scope_holds_at_least_one_instance(self):
        self.assertEqual(blocking_kinds("module m\nO {}\nscope O 0\n"), Counter({"SYNTAX": 1}))
        self.assertEqual(blocking_kinds("module m\nO {}\nscope O 7\n"), Counter({"TOO_LARGE": 1}))

    def test_a_scenario_is_replayed_in_every_given_world(self):
        passing = GUARDED + "run s: M = A & (G = On | G = Off) -> Go, Go -> M = B\n"
        findings = [f for f in check(parse_module(passing)) if f.blocking]
        self.assertEqual([f.kind for f in findings], ["SCENARIO_FAILED"])
        self.assertIn("ends in C instead of B when G=Off", findings[0].message)
        empty = GUARDED + "run s: M = A & G = On & G = Off -> Go -> M = B\n"
        self.assertEqual(blocking_kinds(empty), Counter({"SCENARIO_FAILED": 1}))


class PremiseTest(unittest.TestCase):
    def test_an_assumption_removes_worlds_without_being_checked(self):
        counts = blocking_kinds(FLAGGED + "assume a: Flag = On => M = A\n")
        self.assertEqual(counts["INVARIANT_VIOLATED"], 0)
        self.assertEqual(counts["UNREACHABLE"], 1)

    def test_an_assumption_over_machine_states_removes_the_joint_state(self):
        counts = blocking_kinds(FREE_PAIR + "assume apart: !(T = Done & P = Bad)\n")
        self.assertEqual(counts["INVARIANT_VIOLATED"], 0)
        self.assertEqual(counts["TRAP"], 2)

    def test_assumptions_that_rule_out_the_start_contradict(self):
        findings = [f for f in check(parse_module(FREE_PAIR + "assume a: T = Done\n")) if f.kind == "CONTRADICTION"]
        self.assertEqual(len(findings), 1)
        self.assertIn("rule out the start", findings[0].message)

    def test_an_assumption_is_rendered_with_its_formula(self):
        module = parse_module(FLAGGED + 'assume a: M = B => Flag = On\ntext { a why "The flag stays on." }\n')
        document = render(module, check(module), "en")
        self.assertIn("## Premises\n\n- The flag stays on.", document)
        self.assertIn("- a: `M = B ⇒ Flag = On`", document)


class AssertionTest(unittest.TestCase):
    def failures(self, text: str) -> list[str]:
        return [f.message for f in check(parse_module(text)) if f.kind == "ASSERTION_FAILED"]

    def test_always_reports_the_path_to_a_failing_state(self):
        failures = self.failures(FREE_PAIR + "prop a: always T = Done => P = Ok\n")
        self.assertEqual(len(failures), 1)
        self.assertIn("assertion a fails after:", failures[0])
        self.assertIn("(P=Bad, T=Done)", failures[0])

    def test_always_passes_when_guards_keep_it(self):
        self.assertEqual(self.failures(GUARDED_PAIR + "prop a: always T = Done => P = Ok\n"), [])

    def test_always_reads_every_admissible_enum_value(self):
        self.assertEqual(len(self.failures(FLAGGED + "prop a: always M = B => Flag = On\n")), 1)
        kept = FLAGGED + "assume keep: M = B => Flag = On\nprop a: always M = B => Flag = On\n"
        self.assertEqual(self.failures(kept), [])

    def test_reachable_needs_one_state(self):
        self.assertEqual(self.failures(FREE_PAIR + "prop r: reachable T = Done & P = Bad\n"), [])
        failures = self.failures(GUARDED_PAIR + "prop r: reachable T = Done & P = Bad\n")
        self.assertEqual(failures, ["assertion r holds in no reachable state"])

    def test_can_reads_the_states_ahead(self):
        failures = self.failures(GUARDED_PAIR + "prop live: always can T = Done\n")
        self.assertEqual(failures, ["assertion live fails after: P: Fail (P=Bad, T=Open)"])
        self.assertEqual(self.failures(GUARDED_PAIR + "prop live: always P = Ok => can T = Done\n"), [])

    def test_an_assertion_needs_no_machine(self):
        base = "module m\nS : {A, B}\nassume never_a: !(S = A)\n"
        self.assertEqual(self.failures(base + "prop a: always S = B\n"), [])
        self.assertEqual(len(self.failures(base + "prop a: reachable S = A\n")), 1)

    def test_an_assertion_names_defined_values(self):
        self.assertEqual(blocking_kinds(FREE_PAIR + "prop a: always T = Gone\n")["UNDEFINED"], 1)

    def test_can_and_the_mode_are_part_of_the_syntax(self):
        with self.assertRaises(PdlSyntaxError):
            parse_module(FREE_PAIR + "inv i: can T = Done\n")
        with self.assertRaises(PdlSyntaxError):
            parse_module(FREE_PAIR + "prop a: T = Done\n")

    def test_an_assertion_is_rendered_with_its_formula(self):
        module = parse_module(GUARDED_PAIR + 'prop live: always P = Ok => can T = Done\ntext { live why "A good photo lets the task finish." }\n')
        document = render(module, check(module), "en")
        self.assertIn("## Verified properties\n\n- A good photo lets the task finish.", document)
        self.assertIn("- live: `always P = Ok ⇒ can (T = Done)`", document)


SHOP = (
    "module m\nexternal Sys\nGrade : {Gold, Basic}\n"
    "Dealer key (id) passive { id: Text\ngrade: Grade fixed }\n"
    "Order key (id) passive { id: Text\ndealer: Dealer fixed\nbackup: Dealer? }\n"
    "scope Dealer 2\nscope Order 2\n"
    "Flow of Order : {Open, Done} init Open final {Done}\n"
    "Flow.Finish @Sys {\nFlow = Open & this.dealer.grade = Gold => Flow' = Done\n"
    "Flow = Open => reject\nFlow = Done => reject\n}\n"
)
GOLD_ONLY = "assume all_gold: all d in Dealer: d.grade = Gold\n"


class RelationTest(unittest.TestCase):
    def failures(self, text: str) -> list[str]:
        return [f.message for f in check(parse_module(text)) if f.kind == "ASSERTION_FAILED"]

    def test_each_instance_runs_its_own_machine(self):
        text = SHOP + GOLD_ONLY + "prop apart: reachable Order1.Flow = Done & Order2.Flow = Open\n"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_a_fixed_field_that_blocks_an_instance_is_a_trap(self):
        findings = [f for f in check(parse_module(SHOP)) if f.blocking]
        self.assertEqual([f.kind for f in findings], ["TRAP"])
        self.assertIn("state Open of Order1.Flow cannot reach a terminal state", findings[0].message)
        self.assertIn("Dealer1.grade=Basic", findings[0].message)

    def test_a_path_reads_through_a_reference(self):
        holds = SHOP + GOLD_ONLY + "prop a: always all o in Order: o.Flow = Done => o.dealer.grade = Gold\n"
        self.assertEqual(self.failures(holds), [])
        fails = SHOP + GOLD_ONLY + "prop a: always all o in Order: o.dealer = Dealer1\n"
        self.assertEqual(len(self.failures(fails)), 1)

    def test_a_field_that_is_not_fixed_changes_between_transitions(self):
        text = SHOP.replace("grade: Grade fixed", "grade: Grade")
        text += "prop a: always all o in Order: o.Flow = Done => o.dealer.grade = Gold\n"
        self.assertEqual(len(self.failures(text)), 1)

    def test_a_guard_reads_the_other_instances(self):
        guard = "Flow = Open & this.dealer.grade = Gold"
        alone = guard + " & (all p in Order: p = this | p.dealer != this.dealer | p.Flow = Open)"
        one = "prop one: always all a in Order: all b in Order: a = b | a.dealer != b.dealer | a.Flow = Open | b.Flow = Open\n"
        self.assertEqual(len(self.failures(SHOP + GOLD_ONLY + one)), 1)
        self.assertEqual(self.failures(SHOP.replace(guard, alone) + GOLD_ONLY + one), [])

    def test_exists_needs_one_instance(self):
        text = SHOP + GOLD_ONLY + "prop some_open: always some o in Order: o.Flow = Open\n"
        failures = self.failures(text)
        self.assertEqual(len(failures), 1)
        self.assertIn("Order1.Flow=Done", failures[0])
        self.assertIn("Order2.Flow=Done", failures[0])

    def test_an_optional_field_can_be_missing(self):
        text = SHOP + GOLD_ONLY + "prop a: reachable Order1.backup = none\nprop b: always Order1.backup.grade = Gold\n"
        failures = self.failures(text)
        self.assertEqual(len(failures), 1)
        self.assertIn("assertion b", failures[0])

    def test_an_inequality_through_a_missing_reference_is_false(self):
        failures = self.failures(SHOP + GOLD_ONLY + "prop a: reachable Order1.backup.grade != Gold\n")
        self.assertEqual(failures, ["assertion a holds in no reachable state"])
        self.assertEqual(self.failures(SHOP + GOLD_ONLY + "prop a: reachable !(Order1.backup.grade = Gold)\n"), [])

    def test_a_rule_reads_the_instance_it_applies_to(self):
        base = SHOP.replace("Order key (id) passive {", "Order key (id) {") + "actor Clerk\naction Edit\n"
        covered = base + "permit Clerk Edit Order: this.Flow = Open\nforbid Clerk Edit Order: this.Flow = Done\n"
        self.assertEqual(blocking_kinds(covered + GOLD_ONLY), Counter())
        gap = base + "permit Clerk Edit Order: this.Flow = Open\n"
        self.assertEqual(blocking_kinds(gap + GOLD_ONLY), Counter({"UNCOVERED": 1}))

    def test_a_scenario_replays_the_first_instance(self):
        text = SHOP + GOLD_ONLY + "run s: Flow = Open & this.dealer.grade = Gold -> Finish -> Flow = Done\n"
        self.assertEqual(blocking_kinds(text), Counter())

    def test_relational_errors_are_reported(self):
        for formula, part in (
            ("all o in Order: o.missing = Gold", "no field, machine, or counter named missing"),
            ("all o in Order: o.id = Gold", "which a formula cannot read"),
            ("all o in Order: o.dealer = Gold", "Gold is not a value of"),
            ("stranger.grade = Gold", "not a bound variable"),
            ("all o in Order: o.dealer.grade.more = Gold", "not an entity instance"),
        ):
            messages = [f.message for f in check(parse_module(SHOP + GOLD_ONLY + f"prop a: always {formula}\n")) if f.kind == "UNDEFINED"]
            self.assertEqual(len(messages), 1, formula)
            self.assertIn(part, messages[0])

    def test_a_scope_names_a_defined_entity_within_the_limit(self):
        self.assertEqual(blocking_kinds("module m\nscope Ghost 2\n"), Counter({"UNDEFINED": 1}))
        self.assertEqual(blocking_kinds("module m\nE passive {}\nscope E 9\n"), Counter({"TOO_LARGE": 1}))
        unscoped = SHOP.replace("scope Order 2\n", "")
        self.assertIn("UNDEFINED", blocking_kinds(unscoped))

    def test_the_instance_machine_and_the_quantifier_are_rendered(self):
        module = parse_module(SHOP + GOLD_ONLY + "prop a: always some o in Order: o.Flow = Open\n")
        document = render(module, check(module), "en")
        self.assertIn("- One flow for each: Order", document)
        self.assertIn("In Open when this.dealer.grade is Gold, Finish moves to Done.", document)
        self.assertIn("dealer: Dealer [fixed]", document)
        self.assertIn("- a: `always ∃ o ∈ Order : o.Flow = Open`", document)


PARCEL = """
module m
actor Courier
external Gateway
Flag : {No, Yes}
Parcel key (id) passive { id: Text, paid: Flag var init No }
scope Parcel 2
Flow of Parcel : {Packed, Shipped} init Packed final {Shipped}
Billing of Parcel : {Open, Settled} init Open final {Settled}
Billing.Pay @Gateway {
    Billing = Open => Billing' = Settled & this.paid' = Yes
    else reject
}
Flow.Ship @Courier {
    Flow = Packed & this.paid = Yes => Flow' = Shipped
    else reject
}
prop shipped_is_paid: always all p in Parcel: p.Flow = Shipped => p.paid = Yes
prop stays_paid: always all p in Parcel: p.Billing = Settled => p.paid = Yes
"""


class FieldUpdateTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in check(syntax.parse_module(text)) if f.blocking]

    def test_a_var_field_keeps_the_value_that_a_clause_sets(self):
        self.assertEqual(self.findings(PARCEL), [])

    def test_a_var_field_starts_at_its_initial_value(self):
        findings = self.findings(PARCEL.replace("this.paid' = Yes", "this.paid' = No"))
        self.assertEqual([kind for kind, _ in findings], ["UNREACHABLE", "ASSERTION_FAILED"])
        self.assertIn("Parcel1.paid=No", findings[1][1])

    def test_a_field_without_var_still_changes_between_transitions(self):
        findings = self.findings(PARCEL.replace(" var init No", "").replace(" & this.paid' = Yes", ""))
        self.assertEqual([kind for kind, _ in findings], ["ASSERTION_FAILED", "ASSERTION_FAILED"])

    def test_a_clause_sets_only_a_var_field_to_one_of_its_values(self):
        plain = self.findings(PARCEL.replace(" var init No", ""))
        self.assertIn(("UNDEFINED", "this.paid is not a var field, so a clause cannot set it"), plain)
        wrong = self.findings(PARCEL.replace("this.paid' = Yes", "this.paid' = Maybe"))
        self.assertIn(("UNDEFINED", "Maybe is not a value of this.paid"), wrong)
        start = self.findings(PARCEL.replace("init No", "init Maybe"))
        self.assertIn(("UNDEFINED", "initial value Maybe is not a value of Parcel.paid"), start)

    def test_clauses_that_set_a_field_differently_contradict(self):
        text = PARCEL.replace("    else reject\n}\nFlow.Ship", "    Billing = Open => Billing' = Settled\n}\nFlow.Ship")
        self.assertIn(("CONTRADICTION", "Open on Pay changes the fields in different ways"), self.findings(text))

    def test_the_solver_agrees_with_enumeration(self):
        broken = PARCEL.replace("this.paid' = Yes", "this.paid' = No")
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            self.assertEqual(self.findings(PARCEL)[1:], [])
            solved = self.findings(broken)[1:]
        self.assertEqual(solved, self.findings(broken))

    def test_a_run_applies_the_update(self):
        run = "run paid: Billing = Open -> Pay -> Billing = Settled\n"
        self.assertEqual(self.findings(PARCEL + run), [])

    def test_the_module_is_written_back_and_rendered(self):
        module = syntax.parse_module(PARCEL)
        text = to_text(module)
        self.assertIn("paid: Flag var init No", text)
        self.assertIn("Billing = Open => Billing' = Settled & this.paid' = Yes", text)
        self.assertEqual(to_text(syntax.parse_module(text)), text)
        document = render(module, check(module), "en")
        self.assertIn("Pay moves to Settled. (actor: Gateway) (sets: Flag = Yes)", document)
        self.assertIn("paid: Flag [starts as: No]", document)


PHOTOS = """
module photos
actor Labeler
Label : {Empty, Assigned} init Empty cyclic
Example : {Absent, Present, Dropped} init Absent cyclic
Label.Assign @Labeler {
    Label = Empty => Label' = Assigned
    else reject
}
Label.Clear @Labeler {
    Label = Assigned & Example = Present => Label' = Empty & Example' = Dropped
    Label = Assigned & Example != Present => Label' = Empty
    else reject
}
Example.Mark @Labeler {
    Example = Absent & Label = Assigned => Example' = Present
    else reject
}
Example.Restore @Labeler {
    Example = Dropped => Example' = Absent
    else reject
}
inv example_has_label: Example = Present => Label = Assigned
"""
PHOTOS_TEXT = 'text {\nLabel "라벨"\nLabel.Clear "해제"\nExample "예시"\nExample.Dropped "삭제됨"\n}\n'
BASELINE = """
module baseline
actor Operator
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
"""
BASELINE_CHANGE = "(all r in Run: r != this => r.Baseline' = No) & "
KINDS = BASELINE.replace("{ id: Text }", "{ id: Text, kind: Kind fixed }").replace("actor Operator", "actor Operator\nKind : {A, B}")
KINDS = KINDS.replace("r != this =>", "r != this & r.kind = this.kind =>").replace("inv one_baseline", "inv one_baseline_per_kind")
KINDS = KINDS.replace("=> a = b", "& a.kind = b.kind => a = b")
PHOTO_COPIES = """
module m
actor X
Photo key (id) passive { id: Text }
scope Photo 2
Label of Photo : {Empty, Assigned} init Empty cyclic
Example of Photo : {Absent, Present} init Absent cyclic
Label.Assign @X {
    Label = Empty => this.Label' = Assigned
    else reject
}
Label.Clear @X {
    Label = Assigned => Label' = Empty & this.Example' = Absent
    else reject
}
Example.Mark @X {
    Example = Absent & this.Label = Assigned => Example' = Present
    else reject
}
Example.Unmark @X {
    Example = Present => Example' = Absent
    else reject
}
inv example_has_label: all p in Photo: p.Example = Present => p.Label = Assigned
"""


class ChangeTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in check(parse_module(text)) if f.blocking]

    def error(self, text: str) -> str:
        with self.assertRaises(PdlSyntaxError) as raised:
            parse_module(text)
        return raised.exception.message

    def test_each_form_of_a_change_is_parsed(self):
        clause = "Baseline = No => Baseline' = Yes & Other' = On & Run2.Baseline' = No & this.flag' = On & CHANGE"
        text = BASELINE.replace("Baseline = No => (all r in Run: r != this => r.Baseline' = No) & Baseline' = Yes", clause)
        text = text.replace("{ id: Text }", "{ id: Text, flag: Flag var init Off }").replace("actor Operator", "actor Operator\nFlag : {Off, On}")
        text += "Other : {Off, On} init Off cyclic\n"
        condition = And([Atom("r", "!=", "this"), Atom("r.flag", "=", "On")])
        for change, expected in (
            ("all r in Run: r.flag' = Off", Change("r", "Run", "r.flag", "Off")),
            ("∀ r in Run: r.Baseline' = No", Change("r", "Run", "r.Baseline", "No")),
            ("all r in Run: r != this & r.flag = On => r.Baseline' = No", Change("r", "Run", "r.Baseline", "No", condition)),
        ):
            with self.subTest(change=change):
                transition = parse_module(text.replace("CHANGE", change)).machines[0].transitions[0]
                self.assertEqual((transition.target, transition.stays), ("Yes", False))
                self.assertEqual(transition.updates, [("Other", "On"), ("Run2.Baseline", "No"), ("this.flag", "On")])
                self.assertEqual(transition.changes, [expected])
        own = parse_module(BASELINE.replace("Baseline = Yes => Baseline' = No", "Baseline = Yes => this.Baseline' = No"))
        self.assertEqual([(t.target, t.updates, t.stays) for t in own.machines[0].transitions][1], ("No", [], False))

    def test_a_change_for_every_instance_takes_parentheses_when_another_change_follows_it(self):
        accepted = (
            "Baseline = No => (all r in Run: r != this => r.Baseline' = No) & Baseline' = Yes",
            "Baseline = No => Baseline' = Yes & all r in Run: r != this => r.Baseline' = No",
            "Baseline = No => Baseline' = Yes & all r in Run: (all s in Run: s.Baseline = No) => r.Baseline' = No",
        )
        for clause in accepted:
            with self.subTest(clause=clause):
                parse_module(BASELINE.replace(BASELINE_CHANGE + "Baseline' = Yes", clause.removeprefix("Baseline = No => ")))
        refused = (
            ("all r in Run: r != this => r.Baseline' = No & Baseline' = Yes", "so it takes parentheses when another change follows it"),
            ("(Baseline' = Yes)", "parentheses in an outcome hold a change for every instance"),
            ("some r in Run: r.Baseline' = No", "so a change cannot start with some"),
            ("∃ r in Run: r.Baseline' = No", "so a change cannot start with some"),
            ("all r in Run: all s in Run: s.Baseline' = No", "cannot hold another change for every instance"),
            ("all r in Run: r != this => all s in Run: s.Baseline' = No", "cannot hold another change for every instance"),
            ("all r in Run: all s in Run: s.Baseline = No => r.Baseline' = No", "a quantifier in its condition takes parentheses"),
            ("all r in Run: this.Baseline' = No", "the change of all r in Run sets a machine or a field of r, written as r.<name>"),
        )
        for outcome, message in refused:
            with self.subTest(outcome=outcome):
                self.assertIn(message, self.error(BASELINE.replace(BASELINE_CHANGE + "Baseline' = Yes", outcome)))

    def test_a_clause_changes_another_machine_in_the_same_step(self):
        self.assertEqual(self.findings(PHOTOS), [])
        findings = self.findings(PHOTOS.replace(" & Example' = Dropped", ""))
        self.assertEqual([kind for kind, _ in findings], ["UNREACHABLE", "TRAP", "INVARIANT_VIOLATED"])
        self.assertIn("fails after: Label: Assign -> Example: Mark -> Label: Clear", findings[2][1])

    def test_a_state_that_another_event_sets_is_reachable_and_left(self):
        module = expand(parse_module(PHOTOS))[0]
        example = module.machines[1]
        index = Index(module)
        self.assertEqual(check_machine(example, index, {("Present", "Dropped")}), [])
        self.assertEqual(
            [f.message for f in check_machine(example, index)],
            ["state Dropped of Example cannot be reached", "state Present of Example cannot return to the initial state"],
        )
        self.assertEqual(entering(module.machines), {"Example": {("Present", "Dropped")}})
        unguarded = PHOTOS.replace("Label = Assigned & Example = Present =>", "Label = Assigned =>").replace(
            "    Label = Assigned & Example != Present => Label' = Empty\n", ""
        )
        edges = entering(expand(parse_module(unguarded))[0].machines)
        self.assertEqual(edges, {"Example": {("Absent", "Dropped"), ("Present", "Dropped"), ("Dropped", "Dropped")}})

    def test_a_clause_changes_the_copy_of_this_or_of_a_named_instance(self):
        self.assertEqual(self.findings(PHOTO_COPIES), [])
        findings = self.findings(PHOTO_COPIES.replace("this.Example' = Absent", "Photo2.Example' = Absent"))
        self.assertEqual([kind for kind, _ in findings], ["INVARIANT_VIOLATED"])
        self.assertIn("Photo1.Example=Present, Photo1.Label=Empty", findings[0][1])
        transition = parse_module(PHOTO_COPIES).machines[0].transitions[0]
        self.assertEqual((transition.target, transition.updates), ("Assigned", []))

    def test_marking_one_baseline_unmarks_every_other_run(self):
        self.assertEqual(self.findings(BASELINE), [])
        findings = check(parse_module(BASELINE.replace(BASELINE_CHANGE, "")))
        self.assertEqual([f.kind for f in findings], ["INVARIANT_VIOLATED"])
        self.assertEqual(findings[0].witness.path if findings[0].witness else [], ["Run1.Baseline: Set", "Run2.Baseline: Set"])

    def test_an_undecided_condition_splits_the_clause(self):
        self.assertEqual(self.findings(KINDS), [])
        machine = expand(parse_module(KINDS))[0].machines[0]
        copies = [t for t in machine.transitions if t.event == "Set"]
        self.assertEqual([t.variant for t in copies], [0, 1, 2, 3])
        self.assertEqual([len(t.updates) for t in copies], [2, 1, 1, 0])
        self.assertEqual(len({t.line for t in copies}), 1)
        across = KINDS.replace("& a.kind = b.kind ", "")
        self.assertEqual([kind for kind, _ in self.findings(across)], ["INVARIANT_VIOLATED"])
        other = KINDS.replace("r.kind = this.kind", "r.kind != this.kind")
        self.assertEqual([kind for kind, _ in self.findings(other)], ["INVARIANT_VIOLATED"])

    def test_the_copies_of_a_clause_count_as_one_clause(self):
        free = KINDS.replace("kind: Kind fixed", "kind: Kind").replace("& a.kind = b.kind ", "")
        self.assertEqual([kind for kind, _ in self.findings(free)], ["INVARIANT_VIOLATED"])
        self.assertEqual(len([t for t in expand(parse_module(free))[0].machines[0].transitions if t.event == "Set"]), 4)
        ownerless = self.findings(KINDS.replace("Baseline.Set @Operator", "Baseline.Set"))
        self.assertEqual([kind for kind, _ in ownerless], ["OWNERLESS"])
        clash = KINDS.replace("    else reject\n}\nBaseline.Clear", "    Baseline = No & this.kind = A => Baseline' = Yes\n    else reject\n}\nBaseline.Clear")
        conflicts = [message for kind, message in self.findings(clash) if kind == "CONTRADICTION"]
        self.assertEqual(len(conflicts), 1)
        self.assertIn("No on Set has conflicting outcomes when ", conflicts[0])
        self.assertIn("Run1.kind=A", conflicts[0])
        gap = KINDS.replace("    else reject\n}\nBaseline.Clear", "}\nBaseline.Clear")
        self.assertEqual([kind for kind, _ in self.findings(gap)], ["UNHANDLED"])
        for text, expected in ((KINDS, Counter()), (clash, Counter({"CONTRADICTION": 1})), (gap, Counter())):
            with mock.patch("pdl.checks.worlds", side_effect=static_only):
                solved = Counter(f.kind for f in check(parse_module(text)) if f.kind in ("CONTRADICTION", "UNCOVERED"))
            self.assertEqual(solved, expected)
        module = parse_module(KINDS)
        for language, sentence in (("ko", "'Set'가 일어나면"), ("en", ", Set moves to")):
            self.assertEqual(render(module, check(module), language).count(sentence), 1)

    def test_two_changes_that_set_one_variable_differently_contradict(self):
        message = "the changes of the clause set Run1.Baseline to Yes and No in one step"
        reaching = BASELINE.replace("r != this => ", "")
        self.assertEqual(self.findings(reaching), [("CONTRADICTION", message)])
        self.assertEqual([kind for kind, _ in self.findings(reaching.replace("r.Baseline' = No", "r.Baseline' = Yes"))], ["INVARIANT_VIOLATED"])
        twice = PHOTOS.replace("Example' = Dropped", "Example' = Dropped & Example' = Absent")
        self.assertEqual(self.findings(twice)[0], ("CONTRADICTION", "the changes of the clause set Example to Dropped and Absent in one step"))
        self.assertEqual(self.findings(PHOTOS.replace("Example' = Dropped", "Example' = Dropped & Example' = Dropped")), [])
        possible = KINDS.replace("r != this & r.kind = this.kind", "r.kind = A")
        self.assertIn(("CONTRADICTION", message), self.findings(possible))
        impossible = KINDS.replace("r != this & r.kind = this.kind", "r.kind = A & this.kind = B")
        self.assertNotIn("CONTRADICTION", [kind for kind, _ in self.findings(impossible)])

    def test_a_change_that_reaches_its_own_copy_moves_a_clause_that_names_no_next_state(self):
        reset = BASELINE.replace("Baseline = Yes => Baseline' = No", "Baseline = Yes => all r in Run: r.Baseline' = No")
        self.assertEqual(self.findings(reset), [])
        transition = next(t for t in expand(parse_module(reset))[0].machines[0].transitions if t.event == "Clear")
        self.assertEqual((transition.source, transition.target), ("Yes", "No"))
        self.assertIn("Baseline = Yes => all r in Run: r.Baseline' = No", to_text(parse_module(reset)))

    def test_a_change_names_a_machine_a_state_an_instance_and_a_scoped_entity(self):
        cases = (
            ("GLOBAL", "Ghost' = On", "Ghost is not a machine, so a clause cannot set it"),
            ("GLOBAL", "Mark' = On", "Mark belongs to entity Run, so a clause sets the copy of an instance, such as this.Mark"),
            ("GLOBAL", "Tries' = None", "counter Tries belongs to another machine, so a clause cannot set it"),
            ("GLOBAL", "Tries' = 1", "counter Tries in Off -> On on Flip is not a counter of Other"),
            ("LOCAL", "Other' = Maybe", "Maybe is not a state of Other"),
            ("LOCAL", "this.Mark' = Maybe", "Maybe is not a state of this.Mark"),
            ("LOCAL", "Run9.Mark' = On", "Run9 in Run9.Mark is not a bound variable or an entity instance"),
            ("LOCAL", "this.Ghost' = On", "Run has no field, machine, or counter named Ghost"),
            ("LOCAL", "this.Tries' = 1", "this.Tries is a counter, which only a clause of its own machine sets"),
            ("LOCAL", "all r in Ghost: r.Mark' = On", "entity Ghost of the change is not defined"),
            ("LOCAL", "all r in Item: r.Mark' = On", "entity Item of the change has no scope"),
            ("LOCAL", "all r in Run: r.Mark' = Maybe", "Maybe is not a state of r.Mark"),
        )
        base = BASELINE.replace("Run key (id)", "Item passive {}\nRun key (id)").replace("Baseline' = No\n", "Baseline' = No & LOCAL\n")
        base += "Other : {Off, On} init Off cyclic\nOther.Flip @Operator {\nOther = Off => Other' = On & GLOBAL\nelse reject\n}\n"
        base += "Baseline.Tries : 0..2\nMark of Run : {Off, On} init Off cyclic\n"
        for place, change, message in cases:
            with self.subTest(change=change):
                text = base.replace(place, change).replace(" & GLOBAL", "").replace(" & LOCAL", "")
                self.assertIn(("UNDEFINED", message), self.findings(text))
        own = BASELINE.replace("Baseline = Yes => Baseline' = No", "Baseline = Yes => Tries' = None") + "Baseline.Tries : 0..2\n"
        self.assertEqual(self.error(own), "Tries' must be a number or Tries plus a number")

    def test_a_run_sees_the_changes_of_another_machine(self):
        joint = "run r: Label = Empty & Example = Absent -> Label.Assign, Example.Mark, Label.Clear -> Label = Empty & Example = {}\n"
        self.assertEqual(self.findings(PHOTOS + joint.format("Dropped")), [])
        self.assertEqual(self.findings(PHOTOS + joint.format("Present")), [("SCENARIO_FAILED", "scenario r ends with Example is Dropped instead of Present")])
        self.assertEqual(self.findings(BASELINE + "run s: Baseline = No -> Set, Clear, Set -> Baseline = Yes\n"), [])

    def test_the_solver_agrees_with_enumeration(self):
        pair = KINDS.replace("scope Run 3", "scope Run 2")
        for text in (PHOTOS.replace(" & Example' = Dropped", ""), BASELINE, BASELINE.replace(BASELINE_CHANGE, ""), pair.replace("r.kind = this.kind", "r.kind != this.kind")):
            listed = [(f.kind, f.line) for f in check(parse_module(text)) if f.kind == "INVARIANT_VIOLATED"]
            with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
                solved = [(f.kind, f.line) for f in check(parse_module(text)) if f.kind == "INVARIANT_VIOLATED"]
            self.assertEqual(solved, listed, text[:40])

    def test_the_document_shows_the_changes(self):
        module = parse_module(PHOTOS + PHOTOS_TEXT)
        korean = render(module, check(module))
        self.assertIn("'해제'가 일어나면 'Empty' 상태가 된다. (주체: Labeler) (함께 변경: 예시 = 삭제됨)", korean)
        self.assertIn("- 다른 사건이 변경: 라벨의 '해제' -> 삭제됨", korean)
        english = render(module, check(module), "en")
        self.assertIn("Clear moves to Empty. (actor: Labeler) (also changes: Example = Dropped)", english)
        self.assertIn("- Changed by other events: Label.Clear -> Dropped", english)
        labels = 'text {\nRun "재현 실행"\nBaseline "기준"\nBaseline.No "아님"\nBaseline.Set "지정"\n}\n'
        module = parse_module(BASELINE.replace("Run2.Baseline", "") + labels)
        self.assertIn("(함께 변경: 재현 실행 r마다 r가 이 재현 실행이 아닐 때 기준 = 아님)", render(module, check(module)))
        self.assertIn("(also changes: every Run r where r is not this: Baseline = No)", render(module, check(module), "en"))
        named = parse_module(BASELINE.replace(BASELINE_CHANGE, "Run2.Baseline' = No & (all r in Run: r.id' = No) & ") + labels)
        self.assertIn("(함께 변경: Run2의 기준 = 아님, 모든 재현 실행: Text = No)", render(named, []))
        self.assertIn("(also changes: Run2.Baseline = No, every Run: Text = No)", render(named, [], "en"))

    def test_the_module_is_written_back(self):
        for text, written in (
            (BASELINE, "Baseline = No => Baseline' = Yes & all r in Run: r != this => r.Baseline' = No"),
            (PHOTOS, "Label = Assigned & Example = Present => Label' = Empty & Example' = Dropped"),
            (
                BASELINE.replace(BASELINE_CHANGE, "(all r in Run: (r = this => r.Baseline = No) => r.Baseline' = No) & (all s in Run: s.Baseline' = No) & "),
                "Baseline' = Yes & (all r in Run: (r = this => r.Baseline = No) => r.Baseline' = No) & all s in Run: s.Baseline' = No",
            ),
        ):
            with self.subTest(written=written):
                printed = to_text(parse_module(text))
                self.assertIn(written, printed)
                self.assertEqual(to_text(parse_module(printed)), printed)

    def test_a_condition_of_a_change_reads_an_imported_machine(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "pose_labels.pdl").write_text(POSE_LABELS, encoding="utf-8")
            audit = POSE_AUDIT.replace(
                "Audit = Open & this.PoseLabeling = Reviewed => Audit' = Passed",
                "Audit = Open => Audit' = Passed & all p in Photo: p.PoseLabeling = Reviewed => p.Audit' = Passed",
            )
            self.assertEqual(unraced(check(parse_module(audit, root / "main.pdl"))), [])
            for changed in ("Audit' = Passed & PoseLabeling' = Pending", "Audit' = Passed & this.PoseLabeling' = Pending"):
                with self.subTest(changed=changed):
                    refused = audit.replace("Audit' = Passed & all p in Photo: p.PoseLabeling = Reviewed => p.Audit' = Passed", changed)
                    messages = [f.message for f in check(parse_module(refused, root / "main.pdl")) if f.kind == "UNDEFINED"]
                    path = changed.rpartition(" & ")[2].removesuffix("' = Pending")
                    self.assertEqual(
                        messages,
                        [f"{path} is refused, because machine PoseLabeling is imported and a module changes only the machines it declares"] * 2,
                    )


SHORTHANDS =PARCEL.replace("this.paid = Yes", "is_paid(this)") + (
    "pred is_paid(p): p.paid = Yes\n"
    "pred settled(p): bill(p) = Settled & is_paid(p)\n"
    "fun bill(p): p.Billing\n"
    "prop named: always all q in Parcel: q.Flow = Shipped => settled(q)\n"
)


class ShorthandTest(unittest.TestCase):
    def error(self, text: str) -> str:
        with self.assertRaises(PdlSyntaxError) as raised:
            syntax.parse_module(text)
        return str(raised.exception)

    def test_a_pred_and_a_fun_stand_for_their_bodies(self):
        module = syntax.parse_module(SHORTHANDS)
        self.assertEqual([f for f in check(module) if f.blocking], [])
        named = module.assertions[-1].formula
        plain = syntax.parse_module(
            PARCEL + "prop named: always all q in Parcel: q.Flow = Shipped => q.Billing = Settled & q.paid = Yes\n"
        )
        self.assertEqual(named, plain.assertions[-1].formula)
        self.assertEqual(module.machines[0].transitions[0].conditions, plain.machines[0].transitions[0].conditions)

    def test_a_pred_that_fails_is_reported_through_the_property_that_uses_it(self):
        text = SHORTHANDS.replace("this.paid' = Yes", "this.paid' = No")
        kinds = [f.kind for f in check(syntax.parse_module(text)) if f.blocking]
        self.assertEqual(kinds, ["UNREACHABLE", "ASSERTION_FAILED"])

    def test_a_pred_without_parameters_names_a_condition(self):
        text = SHORTHANDS + "pred first_paid(): is_paid(Parcel1)\nprop first: reachable first_paid()\n"
        self.assertEqual([f for f in check(syntax.parse_module(text)) if f.blocking], [])

    def test_a_definition_cannot_use_itself(self):
        text = SHORTHANDS + "pred a(p): b(p)\npred b(p): a(p)\n"
        self.assertIn("a is defined in terms of itself", self.error(text))

    def test_the_number_and_the_kind_of_a_use_are_checked(self):
        self.assertIn("is_paid takes 1 arguments but is given 2", self.error(SHORTHANDS + "inv i: is_paid(Parcel1, Parcel2)\n"))
        self.assertIn("is_paid is a pred", self.error(SHORTHANDS + "inv i: Parcel1.paid = is_paid(Parcel1)\n"))

    def test_an_argument_is_not_captured_by_a_quantifier_of_the_definition(self):
        text = SHORTHANDS + "pred alone(p): all q in Parcel: q.Flow = Packed | is_paid(p)\nprop c: always all q in Parcel: alone(q)\n"
        self.assertIn("q is bound in a definition that is also given q", self.error(text))

    def test_definitions_are_written_back_and_listed(self):
        module = syntax.parse_module(SHORTHANDS)
        text = to_text(module)
        self.assertIn("pred settled(p): p.Billing = Settled & p.paid = Yes", text)
        self.assertIn("fun bill(p): p.Billing", text)
        self.assertEqual(to_text(syntax.parse_module(text)), text)
        self.assertIn("- is_paid(p): `p.paid = Yes`", render(module, check(module)))


RETRY = """
module m
actor Clerk
external Bank
Transfer : {Draft, Sent, Failed, Done} init Draft final {Done}
Transfer.Send @Clerk {
    Transfer in {Draft, Failed} => Transfer' = Sent
    else reject
}
Transfer.Settle @Bank {
    Transfer = Sent => Transfer' = Done
    else reject
}
Transfer.Bounce @Bank {
    Transfer = Sent => Transfer' = Failed
    else reject
}
"""


class LivenessTest(unittest.TestCase):
    def failures(self, text: str) -> list[str]:
        return [f.message for f in check(syntax.parse_module(text)) if f.kind == "ASSERTION_FAILED"]

    def test_nothing_has_to_happen_without_a_fair_event(self):
        failures = self.failures(RETRY + "prop done: eventually Transfer = Done\n")
        self.assertEqual(
            failures, ["assertion done fails at the start (Transfer=Draft), because nothing has to happen in Transfer=Draft"]
        )

    def test_a_fair_event_is_taken_while_it_stays_enabled(self):
        text = RETRY + "fair Transfer.Send\nprop sent: eventually Transfer = Sent\n"
        self.assertEqual(self.failures(text), [])

    def test_a_loop_that_takes_every_fair_event_can_repeat_forever(self):
        text = RETRY + "fair Transfer.Send\nfair Transfer.Settle\nfair Transfer.Bounce\nprop done: eventually Transfer = Done\n"
        self.assertEqual(
            self.failures(text),
            [
                "assertion done fails at the start (Transfer=Draft),"
                " because Transfer: Bounce, Transfer: Send can repeat forever after Transfer: Send"
            ],
        )

    def test_a_fair_event_leaves_a_loop_that_never_takes_it(self):
        text = RETRY.replace("Transfer' = Failed", "Transfer' = Sent") + "fair Transfer.Send\nfair Transfer.Settle\n"
        self.assertEqual(self.failures(text + "prop done: eventually Transfer = Done\n"), [])

    def test_eventually_answers_inside_always(self):
        text = RETRY + "fair Transfer.Send\nprop again: always Transfer = Failed => eventually Transfer = Sent\n"
        self.assertEqual(self.failures(text), [])
        failures = self.failures(text.replace("fair Transfer.Send\n", ""))
        self.assertEqual(len(failures), 1)
        self.assertIn("fails after: Transfer: Send -> Transfer: Bounce (Transfer=Failed), because nothing has to happen", failures[0])

    def test_a_fair_event_names_an_event_whose_guard_reads_no_free_value(self):
        text = RETRY.replace("Transfer in {Draft, Failed} =>", "Transfer in {Draft, Failed} & Window = Open =>")
        text += "Window : {Open, Shut}\nfair Transfer.Send\nfair Transfer.Cancel\nfair Other.Send\n"
        text += "prop done: reachable Transfer = Done\n"
        messages = [f.message for f in check(syntax.parse_module(text)) if f.kind == "UNDEFINED"]
        self.assertEqual(
            messages,
            [
                "fair Transfer.Send reads Window, which changes freely, so nothing makes the event happen",
                "event Cancel of fair is not an event of Transfer",
                "machine Other of fair is not defined",
            ],
        )

    def test_eventually_needs_the_enumerated_state_space(self):
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            findings = check(syntax.parse_module(RETRY + "prop done: eventually Transfer = Done\n"))
        self.assertIn("assertion done uses eventually, which needs the enumerated state space", [f.message for f in findings])

    def test_eventually_belongs_to_a_property(self):
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module(RETRY + "inv i: eventually Transfer = Done\n")

    def test_fairness_and_eventually_are_written_back_and_rendered(self):
        module = syntax.parse_module(RETRY + "fair Transfer.Send\nprop sent: eventually Transfer = Sent\n")
        text = to_text(module)
        self.assertIn("fair Transfer.Send\nprop sent: eventually (Transfer = Sent)", text)
        self.assertEqual(to_text(syntax.parse_module(text)), text)
        document = render(module, check(module), "en")
        self.assertIn("## Events assumed to happen while they stay possible\n\n- Transfer: Send", document)
        self.assertIn("- sent: `eventually (Transfer = Sent)`", document)


LOGIN = (
    "module m\nexternal Sys\nconst limit : 1..4\n"
    "Login : {Active, Locked} init Active final {Locked}\nLogin.Tries : 0..limit\n"
    "Login.Fail @Sys {\nLogin = Active & Tries < limit => Tries' = Tries + 1\n"
    "Login = Active & Tries = limit => Login' = Locked\nLogin = Locked => reject\n}\n"
)


class ConstantTest(unittest.TestCase):
    def failures(self, text: str) -> list[str]:
        return [f.message for f in check(parse_module(text)) if f.kind == "ASSERTION_FAILED"]

    def test_a_definition_is_checked_for_every_value_of_a_constant(self):
        self.assertEqual(blocking_kinds(LOGIN + "prop a: always Login = Locked => Tries = limit\n"), Counter())
        failures = self.failures(LOGIN + "prop a: always Tries >= 2 => Login = Locked\n")
        self.assertEqual(failures, ["assertion a fails after: Login: Fail -> Login: Fail with limit=2 (Login=Active, Tries=2, limit=2)"])

    def test_a_guard_that_misses_a_value_of_the_constant_is_uncovered(self):
        text = LOGIN.replace("Tries = limit =>", "Tries = 4 =>")
        self.assertIn("UNCOVERED", blocking_kinds(text))

    def test_a_counter_cannot_pass_the_constant(self):
        text = LOGIN.replace("Tries < limit =>", "Tries <= limit =>").replace("Tries = limit =>", "Tries > limit =>")
        self.assertEqual(blocking_kinds(text)["OVERFLOW"], 1)

    def test_a_scenario_gives_the_constant_a_value(self):
        text = LOGIN + "run s: Login = Active & limit = 2 -> Fail, Fail, Fail -> Login = Locked\n"
        self.assertEqual(blocking_kinds(text), Counter())
        self.assertEqual(blocking_kinds(text.replace("limit = 2", "limit = 3")), Counter({"SCENARIO_FAILED": 1}))

    def test_an_ordering_needs_numbers(self):
        text = GUARDED.replace("G = On =>", "G < On =>")
        self.assertIn("UNIT_MISMATCH", blocking_kinds(text))

    def test_a_counter_maximum_names_a_constant(self):
        self.assertIn("UNDEFINED", blocking_kinds(LOGIN.replace("Tries : 0..limit", "Tries : 0..nothing")))

    def test_a_constant_carries_the_unknown_it_stands_for(self):
        text = LOGIN.replace("const limit : 1..4", "const limit : 1..4 assuming lock_limit")
        text += 'unknown value lock_limit { label "잠금 횟수" source "회의록" provisional "3회" }\ntext { limit "잠금 횟수" }\n'
        module = parse_module(text)
        findings = check(module)
        self.assertEqual([f.kind for f in findings], ["UNVERIFIED"])
        document = render(module, findings)
        self.assertIn("- 잠금 횟수: 1 ~ 4 (가정: 잠금 횟수)", document)
        self.assertIn("(0 ~ 잠금 횟수)", document)
        self.assertIn("'Active' 상태에서 Tries가 잠금 횟수보다 작을 때 'Fail'가 일어나면", document)
        self.assertIn("'Active' 상태에서 Tries가 잠금 횟수일 때 'Fail'가 일어나면", document)
        self.assertIn("In Active when Tries is less than limit, Fail moves to Active.", render(module, findings, "en"))


class SolverTest(unittest.TestCase):
    texts = [
        LIBRARY, UNCOVERED_LIBRARY, COVERED_MACHINE, GUARDED, COUNTER_MACHINE, CROSS_MACHINES, GUARDED_IGNORE,
        GUARDED_PAIR, FLAGGED, FREE_PAIR, SHOP, SHOP + GOLD_ONLY, LOGIN,
        GUARDED.replace("G = Off =>", "G in {On, Off} =>"),
        GUARDED.replace("M = A & G = Off => M' = C\n", ""),
        GUARDED_IGNORE.replace("S = Off => ignore", "S in {On, Off} => ignore"),
        "module m\nS : {A, B, C}\nactor X\naction Do\nR {}\npermit X Do R: S in {A, B}\nforbid X Do R: S != A\n",
        "module m\nS : {A, B}\nassume never_a: !(S = A)\ninv i: S = A\n",
        FREE_PAIR + "prop a: always T = Done => P = Ok\nprop r: reachable T = Done & P = Bad\n",
        GUARDED_PAIR + "prop a: always T = Done => P = Ok\nprop r: reachable T = Done & P = Bad\n",
        FLAGGED + "prop a: always M = B => Flag = On\nprop r: reachable M = B & Flag = Off\n",
        SHOP + GOLD_ONLY + "prop a: always some o in Order: o.Flow = Open\nprop b: always all o in Order: o.dealer = Dealer1\n",
        LOGIN + "prop a: always Tries >= 2 => Login = Locked\nprop b: always Login = Locked => Tries = limit\n",
        "module m\nexternal Ext\n"
        "P : {Ok, Bad} init Ok final {Bad}\nP.Fail @Ext {\nP = Ok => P' = Ok\nP = Bad => ignore\n}\n"
        "T : {Open, Done} init Open final {Done}\n"
        "T.Finish @Ext {\nT = Open & P = Bad => T' = Done\nT = Open => ignore\nT = Done => ignore\n}\n",
    ]

    def test_a_reachability_query_that_reaches_the_timeout_is_undecided(self):
        canceled = mock.patch("z3.Fixedpoint.query", side_effect=z3.Z3Exception(b"canceled"))
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0), canceled:
            found = [(f.kind, f.subject) for f in check(parse_module(CROSS_MACHINES)) if f.blocking]
        self.assertIn(("TOO_LARGE", ("T", "Done")), found)
        self.assertNotIn("UNREACHABLE", [kind for kind, _ in found])
        broken = mock.patch("z3.Fixedpoint.query", side_effect=z3.Z3Exception(b"invalid argument"))
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0), broken, self.assertRaises(z3.Z3Exception):
            check(parse_module(CROSS_MACHINES))

    def test_the_solver_agrees_with_enumeration_on_worlds(self):
        for text in self.texts:
            listed = Counter(f.kind for f in check(parse_module(text)) if f.kind in ("CONTRADICTION", "UNCOVERED"))
            with mock.patch("pdl.checks.worlds", side_effect=static_only):
                solved = Counter(f.kind for f in check(parse_module(text)) if f.kind in ("CONTRADICTION", "UNCOVERED"))
            self.assertEqual(solved, listed, text[:60])

    def test_the_solver_agrees_with_enumeration_on_reachability(self):
        for text in self.texts:
            module = parse_module(text)
            plain = {assertion.line for assertion in module.assertions if "can" not in assertion_text(assertion)}

            def compared(findings):
                return sorted(
                    (f.kind, f.line)
                    for f in findings
                    if " over machine states fails after: " in f.message
                    or "is never reached" in f.message
                    or (f.kind == "ASSERTION_FAILED" and f.line in plain)
                )

            listed = compared(check(module))
            with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
                solved = compared(check(module))
            self.assertEqual(solved, listed, text[:60])

    def test_a_space_too_large_to_enumerate_is_solved(self):
        enums = "".join(f"E{number} : {{A, B, C, D}}\n" for number in range(12))
        every = " & ".join(f"E{number} = A" for number in range(12))
        base = "module m\n" + enums + "actor X\naction Do\nR {}\n"
        gap = [f for f in check(parse_module(base + f"permit X Do R: {every}\n")) if f.blocking]
        self.assertEqual([f.kind for f in gap], ["UNCOVERED"])
        self.assertIn("E0=A, E1=A, E10=A, E11=A, E2=A, E3=A, E4=A, E5=A, E6=A, E7=A, E8=A, E9=B", gap[0].message)
        clash = base + f"permit X Do R: {every}\nforbid X Do R: E0 = A\nforbid X Do R: E0 != A\n"
        self.assertEqual(blocking_kinds(clash), Counter({"CONTRADICTION": 1}))
        covered = base + "permit X Do R: E0 = A\nforbid X Do R: E0 != A\n"
        self.assertEqual(blocking_kinds(covered), Counter())

    def test_an_undecided_query_is_too_large_and_never_a_pass_or_a_contradiction(self):
        cases = (
            (GUARDED.replace("M = A & G = Off => M' = C\n", ""), "pdl.checks.worlds"),
            ("module m\nS : {A, B}\nactor X\naction Do\nR {}\npermit X Do R: S = A\n", "pdl.checks.worlds"),
            ("module m\nS : {A, B}\ninv i: S = A\n", "pdl.checks.ENUMERATION_LIMIT"),
            ("module m\nX { d: Day\ne: Day }\nlaw a: X.d < X.e\nlaw b: X.e < X.d\n", None),
        )
        for text, enumeration in cases:
            with contextlib.ExitStack() as stack:
                if enumeration == "pdl.checks.worlds":
                    stack.enter_context(mock.patch(enumeration, side_effect=static_only))
                elif enumeration:
                    stack.enter_context(mock.patch(enumeration, 0))
                stack.enter_context(mock.patch("pdl.solver.z3.Solver.check", return_value=z3.unknown))
                kinds = Counter(f.kind for f in check(parse_module(text)) if f.blocking)
            self.assertIn("TOO_LARGE", kinds, text)
            self.assertNotIn("CONTRADICTION", kinds, text)

    def test_laws_that_cannot_hold_together_contradict(self):
        base = "module m\nX { d: Day\ne: Day\nf: Day }\n"
        clash = base + "law a: X.d < X.e\nlaw free: X.f < next(X.f)\nlaw b: X.e < X.d\n"
        findings = [f for f in check(parse_module(clash)) if f.blocking]
        self.assertEqual([f.message for f in findings], ["the laws a, b cannot hold together"])
        self.assertEqual(blocking_kinds(base + "law a: X.d < X.e\nlaw b: X.e < next(X.e)\n"), Counter())
        self.assertEqual(blocking_kinds(base + "law a: X.d < before(X.d)\n"), Counter({"CONTRADICTION": 1}))
        months = base + "law a: month_of(X.d) < month_of(X.e)\nlaw b: X.e <= X.d\n"
        self.assertEqual(blocking_kinds(months), Counter({"CONTRADICTION": 1}))


def static_only(index, variables):
    return None


def assertion_text(assertion) -> str:
    from pdl.prose import formula_text

    return formula_text(assertion.formula)


BOOKING = """
module booking

actor Customer, Staff
external Gateway

Booking : {Requested, Confirmed, Cancelled} init Requested final {Confirmed, Cancelled}
Payment : {Unpaid, Paid, Refunded, Void} init Unpaid final {Paid, Refunded, Void}

Booking.Confirm @Staff {
    Booking = Requested & Payment = Paid => Booking' = Confirmed
    else reject as unpaid
}
Booking.Cancel @Customer {
    Booking in {Requested, Confirmed} => Booking' = Cancelled
    else reject
}
Payment.Pay @Gateway {
    Payment = Unpaid & Booking = Requested => Payment' = Paid
    else reject
}
Payment.Refund @Staff {
    Payment = Paid & Booking = Cancelled => Payment' = Refunded
    else reject
}
Payment.Close @Staff {
    Payment = Unpaid & Booking = Cancelled => Payment' = Void
    else reject
}

inv confirmed_is_paid: Booking = Confirmed => Payment = Paid
prop refund_is_possible: always Booking = Cancelled & Payment = Paid => can Payment = Refunded
run pay_then_cancel: Booking = Requested & Payment = Unpaid
    -> Payment.Pay, Booking.Confirm, Booking.Cancel, Payment.Refund
    -> Booking = Cancelled & Payment = Refunded

text {
    module "예약과 결제"
    Booking "예약"
    Booking.Requested "요청됨"
    Booking.Confirm "확정"
    Booking.Confirm.unpaid why "결제 전에는 확정하지 않는다."
    Staff "직원"
    confirmed_is_paid why "확정된 예약은 결제가 끝난 예약이다."
}
"""


class SyntaxTest(unittest.TestCase):
    def kinds(self, text: str) -> Counter:
        return Counter(f.kind for f in check(syntax.parse_module(text)) if f.blocking)

    def test_a_text_entry_takes_only_what_its_name_can_hold(self):
        base = (
            "module m\nS : {A, B}\nE passive { f: Text }\nactor X\naction Do\nR {}\npermit * Do R as r\n"
            "M : {A, B} init A final {B}\nM.Go @X {\nM = A => M' = B as t\nM = B => ignore\n}\ntext {\n%s\n}\n"
        )
        accepted = 'S.A "에이" stored "A"\nE.f "필드" why "x"\nM.A "시작"\nM.Go "진행"\nM.Go.t why "x" after "1일"\nr why "x"'
        syntax.parse_module(base % accepted)
        for entry in ('S.A why "x"', 'M.A why "x"', 'M.Go stored "x"', 'E.f stored "x"', 'M.Go.t "진행"', 'r after "1일"', 'r stored "x"'):
            with self.assertRaises(PdlSyntaxError, msg=entry):
                syntax.parse_module(base % entry)

    def test_a_text_entry_gives_each_attribute_once(self):
        for entry in ('S "a" "b"', 'S why "a" why "b"'):
            with self.assertRaises(PdlSyntaxError, msg=entry):
                syntax.parse_module("module m\nS : {On, Off}\ntext { %s }" % entry)

    def test_a_rule_tag_cannot_repeat_a_definition(self):
        text = "module m\nactor X\naction Do\nR {}\npermit X Do R as R\n"
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module(text)

    def test_an_enum_needs_a_value(self):
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module("module m\nS : {}\n")

    def test_a_number_is_written_in_ascii_digits(self):
        for text in ("module m\nO {}\nscope O ²\n", "module m\nconst c : 1..²\n"):
            with self.assertRaises(PdlSyntaxError, msg=text):
                syntax.parse_module(text)

    def test_a_clause_that_changes_nothing_names_no_actor(self):
        for clause in ("else reject @U", "M = B => ignore @U"):
            text = "module m\nactor U\nM : {A, B} init A final {B}\nM.Go @U {\nM = A => M' = B\n%s\n}\n" % clause
            with self.assertRaises(PdlSyntaxError, msg=clause):
                syntax.parse_module(text)

    def test_an_unknown_takes_only_the_attributes_it_can_hold(self):
        syntax.parse_module('module m\nunknown value a { label "x" source "s" provisional "1" verified no open yes }')
        for unknown in (
            'unknown guess a { source "s" }',
            'unknown value a { source "s" verfied yes }',
            'unknown value a { source "s" verified maybe }',
            'unknown value a { source "s" open "yes" }',
            'unknown value a { source "s" source "t" }',
        ):
            with self.assertRaises(PdlSyntaxError, msg=unknown):
                syntax.parse_module("module m\n" + unknown)

    def test_an_unknown_shares_the_names_of_the_module(self):
        unknown = 'unknown structure %s { source "s" }\n'
        self.assertEqual(self.kinds("module m\n" + unknown % "a" + unknown % "a")["DUPLICATE"], 1)
        self.assertEqual(self.kinds("module m\nS : {A}\n" + unknown % "S")["DUPLICATE"], 1)

    def test_a_module_of_relations_builds(self):
        self.assertEqual(self.kinds(BOOKING), Counter())

    def test_a_missing_guard_breaks_the_invariant(self):
        text = BOOKING.replace("Booking = Requested & Payment = Paid =>", "Booking = Requested =>")
        self.assertEqual(self.kinds(text)["INVARIANT_VIOLATED"], 1)

    def test_else_covers_the_states_that_no_clause_names(self):
        text = BOOKING.replace("    Payment = Paid & Booking = Cancelled => Payment' = Refunded\n    else reject", "    Payment = Paid & Booking = Cancelled => Payment' = Refunded")
        counts = self.kinds(text)
        self.assertEqual(counts["UNHANDLED"], 1)
        self.assertEqual(counts["UNCOVERED"], 1)

    def test_a_clause_names_its_source_states_as_a_set(self):
        module = syntax.parse_module(BOOKING)
        cancel = [(t.source, t.target) for t in module.machines[0].transitions if t.event == "Cancel"]
        self.assertEqual(cancel, [("Requested", "Cancelled"), ("Confirmed", "Cancelled")])
        other = syntax.parse_module(BOOKING.replace("Booking in {Requested, Confirmed} =>", "Booking != Cancelled =>"))
        self.assertEqual([(t.source, t.target) for t in other.machines[0].transitions if t.event == "Cancel"], cancel)

    def test_a_counter_is_updated_through_its_next_value(self):
        text = (
            "module m\nexternal Sys\nconst limit : 1..3\n"
            "Login : {Active, Locked} init Active final {Locked}\nLogin.Tries : 0..limit\n"
            "Login.Fail @Sys {\n  Login = Active & Tries < limit => Tries' = Tries + 1\n"
            "  Login = Active & Tries = limit => Login' = Locked & Tries' = 0\n  else reject\n}\n"
            "prop a: always Login = Locked => Tries = 0\n"
            "run two: Login = Active & limit = 1 -> Fail, Fail -> Login = Locked\n"
        )
        self.assertEqual(self.kinds(text), Counter())
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module(text.replace("Tries' = Tries + 1", "Tries' = limit"))

    def test_the_text_block_supplies_the_document_wording(self):
        module = syntax.parse_module(BOOKING)
        document = render(module, check(module))
        self.assertIn("# 예약과 결제", document)
        self.assertIn("## 업무 흐름: 예약", document)
        self.assertIn("'요청됨' 상태에서 Payment가 'Paid'일 때 '확정'이 일어나면 'Confirmed' 상태가 된다. (주체: 직원)", document)
        self.assertIn("근거: 결제 전에는 확정하지 않는다.", document)
        with self.assertRaises(PdlSyntaxError) as raised:
            syntax.parse_module(BOOKING.replace('Staff "직원"', 'Stuff "직원"'))
        self.assertIn("Stuff, which is not defined", str(raised.exception))
        with self.assertRaises(PdlSyntaxError) as raised:
            syntax.parse_module(BOOKING.replace("confirmed_is_paid why", 'confirmed_is_paid "확정" why'))
        self.assertIn("gives confirmed_is_paid a label, which it does not take", str(raised.exception))

    def test_symbols_are_aliases_of_the_operators(self):
        text = BOOKING.replace(" & ", " ∧ ").replace(" => ", " ⇒ ").replace(" in {", " ∈ {").replace("->", "→")
        self.assertEqual(self.kinds(text), Counter())
        quantified = "module m\nS : {A, B}\nassume a: ∀ v ∈ S: ¬(S = v) ∨ S ≠ B\nprop p: always (some v in S: S = v)\n"
        self.assertEqual(self.kinds(quantified), Counter())

    def test_the_keyword_syntax_is_rejected(self):
        for text, line in (("module m\nenum S = A | B\n", 2), ("module m\nS : {A}\ninvariant i: S = A\n", 3)):
            with self.assertRaises(PdlSyntaxError) as raised:
                syntax.parse_module(text)
            self.assertEqual(raised.exception.line, line)
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module("module m\nS : {A, B}\nassume a: S = A and S = B\n")

    def test_a_run_is_single_or_joint(self):
        single = BOOKING + "run cancel: Booking = Requested -> Cancel -> Booking = Cancelled\n"
        self.assertEqual(self.kinds(single), Counter())
        wrong = BOOKING + "run cancel: Booking = Requested -> Cancel -> Booking = Confirmed\n"
        self.assertEqual(self.kinds(wrong), Counter({"SCENARIO_FAILED": 1}))
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module(BOOKING + "run bad: Booking = Requested -> Cancel, Payment.Pay -> Booking = Cancelled\n")

    def test_an_event_names_a_defined_machine(self):
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module("module m\nGhost.Go { else reject }\n")

    def test_an_import_reads_the_current_syntax(self):
        import tempfile

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "common.pdl").write_text('module common\nS : {On, Off}\nactor X\ntext { S "스위치" }\n', encoding="utf-8")
            text = 'module m\nimport "common.pdl"\naction Do\nR {}\npermit X Do R: S = On\nforbid X Do R: S = Off\n'
            module = syntax.parse_module(text, root / "m.pdl")
            self.assertEqual([f for f in check(module) if f.blocking], [])
            self.assertEqual(module.enums[0].label, "스위치")

    def test_a_computed_value_names_its_type_and_its_sources(self):
        base = (
            "module m\nBill passive { month: Month }\nLine passive { bill: Bill, amount: Money }\n"
            "Other passive { amount: Money }\n"
        )
        good = base + "derive Total of Bill : Money from Line.amount, Line\nscreen Bills of Bill shows Total, Bill.month\n"
        good += 'text { Total "총금액" Bill "청구서" Line "청구 행" Line.amount "금액" }\n'
        self.assertEqual(self.kinds(good), Counter())
        module = syntax.parse_module(good)
        self.assertIn("- 총금액은 청구서의 계산값(Money)이며 청구 행의 금액, 청구 행에서 계산한다.", render(module, check(module)))
        self.assertIn("- Total of Bill is a computed Money from Line.amount, Line.", render(module, check(module), "en"))
        for statement, part in (
            ("derive Total of Bill : Money from Other.amount", "is not linked to Bill"),
            ("derive Total of Bill : Money from Line.missing", "is not a field"),
            ("derive Total of Bill : Money from Ghost", "is not an entity, a field, a computed value, a machine, or an enum"),
            ("derive Total of Bill : Cash from Line.amount", "type Cash of Total is not defined"),
            ("derive Total of Bill : Money from Net\nderive Net of Bill : Money from Total", "is computed from itself"),
        ):
            messages = [f.message for f in check(syntax.parse_module(base + statement + "\n")) if f.kind == "UNDEFINED"]
            self.assertTrue(any(part in message for message in messages), statement)
        self.assertEqual(to_text(module), to_text(syntax.parse_module(to_text(module))))

    def test_a_computed_value_takes_an_entity_type_and_an_optional_mark(self):
        base = "module m\nLevel : {Low, High}\nPhoto passive { taken_on: Day }\nRun passive { photo: Photo }\n"
        for kind in ("Photo", "Photo?", "Money?", "Level?"):
            self.assertEqual(self.kinds(base + f"derive Picked of Run : {kind} from Run\n"), Counter(), kind)
        messages = [f.message for f in check(syntax.parse_module(base + "derive Picked of Run : Cash? from Run\n"))]
        self.assertIn("type Cash? of Picked is not defined", messages)

    def test_a_computed_value_reads_a_machine_of_its_entity_or_a_linked_one(self):
        base = (
            "module m\nPhoto passive { taken_on: Day }\nAudit key (photo) passive { photo: Photo fixed }\nOther passive {}\n"
            "scope Audit 2\nscope Other 1\nDecision of Audit : {Pending, Rejected} init Pending cyclic\nMood of Other : {Calm, Upset} init Calm cyclic\n"
            "Light : {Off, On} init Off cyclic\n"
        )
        for name, statement, expected in (
            ("Cause", "derive Cause of Audit : Text from Decision", []),
            ("Seen", "derive Seen of Photo : Bool from Decision", []),
            ("Glow", "derive Glow of Photo : Bool from Light", []),
            ("Stray", "derive Stray of Photo : Bool from Mood", ["source Mood of Stray is not linked to Photo by a field"]),
            ("Lost", "derive Lost of Photo : Bool from Ghost", ["source Ghost of Lost is not an entity, a field, a computed value, a machine, or an enum"]),
        ):
            findings = check(syntax.parse_module(base + statement + "\n"))
            self.assertEqual([f.message for f in findings if f.subject[:1] == (name,)], expected, statement)

    def test_a_computed_value_of_an_entity_type_reads_as_its_label(self):
        text = (
            "module m\nPhoto passive {}\nAudit key (photo) passive { photo: Photo fixed }\n"
            "Decision of Audit : {Pending, Rejected} init Pending cyclic\nderive Picked of Audit : Photo? from Decision\n"
            'text { Photo "사진" Audit "검수" Decision "판정" Picked "선택 사진" }\n'
        )
        module = syntax.parse_module(text)
        self.assertIn("- 선택 사진은 검수의 계산값(사진?)이며 판정에서 계산한다.", render(module, check(module)))
        self.assertIn("- Picked of Audit is a computed Photo? from Decision.", render(module, check(module), "en"))
        self.assertIn("derive Picked of Audit : Photo? from Decision\n", to_text(module))
        self.assertEqual(to_text(module), to_text(syntax.parse_module(to_text(module))))


DOOR_ELSE = "흐름에 없는 상태의 사건은 문을 바꾸지 않는다."
DOOR = """
module m
actor Clerk
external Gateway
action Approve
permission EditDoor
Door : {Closed, Opened} init Closed cyclic else ignore
Door.Push @Clerk, EditDoor {
    Door = Closed => Door' = Opened
}
Door.Shut @Gateway {
    Door = Opened => Door' = Closed
}
text {
    Door "문"
    Door.Closed "닫힘" stored "CLOSED"
    Door.Opened "열림" stored "OPENED"
    Door.Push "밀기" why "손님이 들어오려고 문을 민다."
    Door.else why "%s"
    Clerk "직원" why "매장에서 문을 관리한다."
    Gateway "출입 시스템" why "출입 기록을 남긴다."
    Approve "승인" why "관리자가 출입을 허락한다."
    EditDoor "문 관리 권한" why "문을 직접 여는 계정에 준다."
}
""" % DOOR_ELSE


CITED = """module m
actor Clerk
external Gateway
Door : {Closed, Opened} init Closed cyclic else ignore
Door.Push @Clerk {
    Door = Closed => Door' = Opened as open
}
Door.Shut @Gateway {
    Door = Opened => Door' = Closed
}
event Ping @Clerk {
    Door = Opened => accept as seen
    else reject
}
text {
    Door.Push "밀기" source "운영 회의록 3행"
    Door.Push.open source "출입 정책 2절"
    Door.else source "출입 정책 4절"
    Ping "확인" source "요구사항 7행"
    Ping.seen source "요구사항 8행"
}
"""


class CitationTest(unittest.TestCase):
    def test_events_clauses_and_else_clauses_take_a_source(self):
        module = parse_module(CITED)
        door = module.machines[0]
        self.assertEqual(door.event_citations, {"Push": "운영 회의록 3행"})
        self.assertEqual([transition.citation for transition in door.transitions], ["출입 정책 2절", ""])
        self.assertEqual({handling.citation for handling in door.handlings}, {"출입 정책 4절"})
        request = module.requests[0]
        self.assertEqual(request.citation, "요구사항 7행")
        self.assertEqual([transition.citation for transition in request.transitions], ["요구사항 8행"])

    def test_the_document_lists_each_source_once_under_its_item(self):
        document = render(parse_module(CITED), [], "ko")
        self.assertIn("- 사건: 밀기\n  - 출처: 운영 회의록 3행\n", document)
        self.assertIn("(주체: Clerk)\n  - 출처: 출입 정책 2절\n", document)
        self.assertEqual(document.count("출처: 출입 정책 4절"), 1)
        self.assertIn("### 확인\n\n출처: 요구사항 7행\n", document)
        self.assertIn("Source: 요구사항 8행", render(parse_module(CITED), [], "en"))

    def test_a_source_survives_formatting(self):
        printed = to_text(parse_module(CITED))
        self.assertIn('Door.Push.c1 source "출입 정책 2절"', printed)
        self.assertEqual(to_text(parse_module(printed)), printed)

    def test_invariants_assumptions_and_properties_take_a_source(self):
        text = CITED.replace("text {\n", "inv opened: Door = Opened | Door = Closed\nprop shuts: reachable Door = Closed\n" "text {\n    opened source \"보안 정책 1절\"\n    shuts source \"요구사항 9행\"\n")
        module = parse_module(text)
        self.assertEqual([module.invariants[0].citation, module.assertions[0].citation], ["보안 정책 1절", "요구사항 9행"])
        document = render(module, [], "ko")
        self.assertIn("- opened\n  - 출처: 보안 정책 1절\n", document)
        self.assertIn("- shuts\n  - 출처: 요구사항 9행\n", document)
        printed = to_text(module)
        self.assertIn('opened source "보안 정책 1절"', printed)
        self.assertEqual(to_text(parse_module(printed)), printed)

    def test_assumptions_and_laws_take_a_source(self):
        text = CITED.replace(
            "text {\n",
            "E passive { a: Month\nb: Month }\n"
            "assume either: Door = Closed | Door = Opened\n"
            "law later: E.b = next(E.a)\n"
            "text {\n"
            '    either source "출입 정책 1절"\n'
            '    later source "월 마감 규정"\n',
        )
        module = parse_module(text)
        self.assertEqual([module.premises[0].citation, module.laws[0].citation], ["출입 정책 1절", "월 마감 규정"])
        document = render(module, [], "ko")
        self.assertIn("- either\n  - 출처: 출입 정책 1절\n", document)
        self.assertIn("- later\n  - 출처: 월 마감 규정\n", document)
        printed = to_text(module)
        self.assertIn('later source "월 마감 규정"', printed)
        self.assertEqual(to_text(parse_module(printed)), printed)

    def test_a_name_that_cannot_hold_a_source_refuses_it(self):
        for entry in ('Door.Closed source "x"', 'Clerk source "x"', 'Door source "x"'):
            with self.assertRaises(PdlSyntaxError, msg=entry) as raised:
                parse_module(CITED.replace("text {\n", "text {\n    %s\n" % entry))
            self.assertIn("which it does not take", str(raised.exception), entry)


class TextAttributeTest(unittest.TestCase):
    def test_events_states_declarations_and_the_machine_else_take_their_text(self):
        module = parse_module(DOOR)
        door = module.machines[0]
        self.assertEqual(door.event_labels, {"Push": "밀기"})
        self.assertEqual(door.event_notes, {"Push": "손님이 들어오려고 문을 민다."})
        self.assertEqual(door.state_labels, {"Closed": "닫힘", "Opened": "열림"})
        self.assertEqual(door.state_stored, {"Closed": "CLOSED", "Opened": "OPENED"})
        self.assertEqual(
            {declaration.name: declaration.why for declaration in module.declarations},
            {
                "Clerk": "매장에서 문을 관리한다.",
                "Gateway": "출입 기록을 남긴다.",
                "Approve": "관리자가 출입을 허락한다.",
                "EditDoor": "문을 직접 여는 계정에 준다.",
            },
        )
        self.assertEqual(
            [(handling.event, handling.kind, handling.why) for handling in door.handlings],
            [("Push", "ignore", DOOR_ELSE), ("Shut", "ignore", DOOR_ELSE)],
        )

    def test_an_event_keeps_the_rationale_of_its_own_else(self):
        text = DOOR.replace("    Door = Opened => Door' = Closed\n", "    Door = Opened => Door' = Closed\n    else reject\n")
        text = text.replace("text {\n", 'text {\n    Door.Shut.else why "닫힌 문은 다시 닫지 않는다."\n')
        handlings = {handling.event: (handling.kind, handling.why) for handling in parse_module(text).machines[0].handlings}
        self.assertEqual(handlings, {"Push": ("ignore", DOOR_ELSE), "Shut": ("reject", "닫힌 문은 다시 닫지 않는다.")})

    def test_the_new_attributes_stay_refused_where_a_name_cannot_hold_them(self):
        for entry in (
            'Door.Push stored "x"',
            'Door.Push after "x"',
            'Door.Closed why "x"',
            'Door.Closed after "x"',
            'Door.else "라벨"',
            'Door.else stored "x"',
            'Clerk stored "x"',
            'EditDoor after "x"',
        ):
            with self.assertRaises(PdlSyntaxError, msg=entry) as raised:
                parse_module(DOOR.replace("text {\n", "text {\n    %s\n" % entry))
            self.assertIn("which it does not take", str(raised.exception), entry)

    def test_the_machine_else_needs_an_else_on_the_machine(self):
        with self.assertRaises(PdlSyntaxError) as raised:
            parse_module(DOOR.replace(" cyclic else ignore", " cyclic"))
        self.assertIn("text names Door.else, which is not defined", str(raised.exception))

    def test_a_member_named_else_keeps_its_own_text(self):
        text = (
            "module m\nactor X\nM : {A, else} init A cyclic else ignore\n"
            "M.Go @X {\nM = A => M' = else\nM = else => M' = A\n}\ntext { M.else \"그 밖\" }\n"
        )
        machine = parse_module(text).machines[0]
        self.assertEqual(machine.state_labels, {"else": "그 밖"})

    def test_the_document_shows_the_new_text_in_both_languages(self):
        module = parse_module(DOOR)
        korean = render(module, check(module))
        for part in (
            "- 상태: 닫힘 [저장값: CLOSED], 열림 [저장값: OPENED]\n",
            "- 사건: 밀기\n  - 근거: 손님이 들어오려고 문을 민다.\n",
            f"- 위에 적은 경우가 아니면 다음 사건은 무시한다: '밀기', 'Shut'\n  - 근거: {DOOR_ELSE}\n",
            "- 문 관리 권한\n  - 근거: 문을 직접 여는 계정에 준다.\n",
        ):
            self.assertIn(part, korean)
        self.assertEqual(korean.count(DOOR_ELSE), 1)
        english = render(module, check(module), "en")
        for part in (
            "- States: Closed [Stored text: CLOSED], Opened [Stored text: OPENED]\n",
            "- Event: Push\n  - Rationale: 손님이 들어오려고 문을 민다.\n",
            f"- Except for the cases above, these events are ignored: 'Push', 'Shut'\n  - Rationale: {DOOR_ELSE}\n",
            "- EditDoor\n  - Rationale: 문을 직접 여는 계정에 준다.\n",
        ):
            self.assertIn(part, english)
        self.assertEqual(english.count(DOOR_ELSE), 1)

    def test_the_document_lists_the_rationale_of_actors_externals_and_actions(self):
        module = parse_module(DOOR)
        korean = render(module, check(module))
        self.assertIn(
            "## 주체와 동작\n\n- 직원 (Clerk)\n  - 근거: 매장에서 문을 관리한다.\n- 출입 시스템 (Gateway)\n  - 근거: 출입 기록을 남긴다.\n"
            "- 승인 (Approve)\n  - 근거: 관리자가 출입을 허락한다.\n\n## 권한\n",
            korean,
        )
        english = render(module, check(module), "en")
        self.assertIn(
            "## Actors and actions\n\n- Clerk\n  - Rationale: 매장에서 문을 관리한다.\n- Gateway\n  - Rationale: 출입 기록을 남긴다.\n"
            "- Approve\n  - Rationale: 관리자가 출입을 허락한다.\n\n## Permissions\n",
            english,
        )
        silent = parse_module(DOOR.replace(' why "매장에서 문을 관리한다."', "").replace(' why "출입 기록을 남긴다."', "").replace(' why "관리자가 출입을 허락한다."', ""))
        self.assertNotIn("## 주체와 동작", render(silent, check(silent)))

    def test_two_states_of_a_machine_can_share_a_stored_text(self):
        shared = parse_module(DOOR.replace('stored "OPENED"', 'stored "CLOSED"'))
        self.assertEqual([finding for finding in check(shared) if finding.blocking], [])
        self.assertEqual(shared.machines[0].state_stored, {"Closed": "CLOSED", "Opened": "CLOSED"})
        instances = SHOP + 'text {\nFlow.Open stored "X"\nFlow.Done stored "X"\n}\n'
        self.assertEqual(Counter(finding.kind for finding in check(parse_module(instances)))["DUPLICATE"], 0)

    def test_consistency_compares_the_stored_texts_of_a_machine(self):
        machine = "module %s\nactor X\nM : {A, B} init A final {B}\nM.Go @X {\nM = A => M' = B\n}\ntext { M.A stored \"%s\" }\n"
        same = [(Path("a.pdl"), parse_module(machine % ("a", "A"))), (Path("b.pdl"), parse_module(machine % ("b", "A")))]
        self.assertEqual(compare(same), [])
        other = [(Path("a.pdl"), parse_module(machine % ("a", "A"))), (Path("b.pdl"), parse_module(machine % ("b", "ALPHA")))]
        self.assertEqual([finding.message for finding in compare(other)], ["machine M differs from a.pdl:3: the stored texts differ"])
        states = [(Path("a.pdl"), parse_module(machine % ("a", "A"))), (Path("b.pdl"), parse_module((machine % ("b", "A")).replace("{A, B}", "{A, B, C}")))]
        self.assertEqual([finding.message for finding in compare(states)], ["machine M differs from a.pdl:3: states differ"])

    def test_the_new_text_attributes_survive_printing(self):
        module = parse_module(DOOR)
        printed = to_text(module)
        again = parse_module(printed)
        self.assertEqual(to_text(again), printed)
        door, reprinted = module.machines[0], again.machines[0]
        self.assertEqual((reprinted.event_notes, reprinted.state_stored), (door.event_notes, door.state_stored))
        self.assertEqual([item.why for item in again.declarations], [item.why for item in module.declarations])
        self.assertEqual([(item.event, item.why) for item in reprinted.handlings], [(item.event, item.why) for item in door.handlings])


EDI_INPUT = """
design edi_input

screen EdiInput @EditEdiRow, Clerk {
    shows EdiRow.quantity, Record.note
    triggers SplitMode.TurnOn, Task.Save
    shows Standing
    assuming toggle_scope
}
screen Blank {}

text {
    design "EDI 입력"
    EdiInput "EDI 입력 화면" note "표 형태로 행을 입력한다."
    EdiInput.EditEdiRow note "입력 권한이 있는 계정만 연다."
    EdiInput.SplitMode.TurnOn note "표 상단의 토글로 실행한다."
    EdiInput.Record.note note "마지막 칼럼에 표시한다."
}
"""


class DesignSyntaxTest(unittest.TestCase):
    def test_a_design_file_links_each_screen_to_the_names_of_the_definition(self):
        design = syntax.parse(EDI_INPUT)
        self.assertIsInstance(design, Design)
        assert isinstance(design, Design)
        screen, blank = design.screens
        self.assertEqual((design.name, design.label, blank.links), ("edi_input", "EDI 입력", []))
        self.assertEqual((screen.label, screen.note, screen.assumes), ("EDI 입력 화면", "표 형태로 행을 입력한다.", ["toggle_scope"]))
        self.assertEqual(
            [(link.kind, link.path, link.note) for link in screen.links],
            [
                ("opens", "EditEdiRow", "입력 권한이 있는 계정만 연다."),
                ("opens", "Clerk", ""),
                ("shows", "EdiRow.quantity", ""),
                ("shows", "Record.note", "마지막 칼럼에 표시한다."),
                ("triggers", "SplitMode.TurnOn", "표 상단의 토글로 실행한다."),
                ("triggers", "Task.Save", ""),
                ("shows", "Standing", ""),
            ],
        )

    def test_a_design_file_prints_back_as_source(self):
        printed = to_text(syntax.parse(EDI_INPUT))
        self.assertEqual(to_text(syntax.parse(printed)), printed)
        self.assertIn("    shows EdiRow.quantity, Record.note, Standing\n    triggers SplitMode.TurnOn, Task.Save\n", printed)
        self.assertEqual(to_text(syntax.parse("design d\nscreen S {}\n")), "design d\n\nscreen S {\n}\n")

    def test_a_file_that_starts_with_module_is_still_a_module(self):
        self.assertIsInstance(syntax.parse("module m\nS : {A}\n"), Module)

    def test_a_design_file_holds_only_screens_and_their_text(self):
        for text, part in (
            ("design d\nS : {A, B}\n", "holds only screens and a text block"),
            ('design d\nunknown value u { source "s" provisional "p" }\n', "holds only screens and a text block"),
            ("design d\n{\n", "holds only screens and a text block"),
            ("design d\nscreen S of E shows E.f\n", "expected '{'"),
            ("design d\nscreen S { hides E.f }\n", "takes shows, triggers, or assuming"),
            ("design d\nscreen S { triggers Task.Save.Now }\n", "written as Machine.Event"),
            ("design d\nscreen S { shows E.f\n", "unexpected end of input"),
            ('design d\nscreen S { shows E.f }\ntext { S why "x" }\n', "S why, which it does not take"),
            ('design d\nscreen S { shows E.f }\ntext { S.E.f "필드" }\n', "S.E.f a label, which it does not take"),
            ('design d\nscreen S { shows E.f }\ntext { S.E.g note "x" }\n', "not a link of screen S"),
            ('design d\nscreen S { shows E.f }\ntext { E "엔티티" }\n', "not a screen of this design"),
            ('design d\nscreen S {}\ntext { design note "x" }\n', "design note, which it does not take"),
        ):
            with self.assertRaises(PdlSyntaxError, msg=text) as raised:
                syntax.parse(text)
            self.assertIn(part, raised.exception.message, text)

    def test_a_module_holds_no_design_screen_and_imports_no_design_file(self):
        for statement in ("screen S @X {\nshows E.f\n}", "screen S {\nshows E.f\n}"):
            with self.assertRaises(PdlSyntaxError, msg=statement) as raised:
                syntax.parse_module("module m\nactor X\nE passive { f: Text }\n" + statement + "\n")
            self.assertIn("only a design file holds", raised.exception.message)
        with self.assertRaises(PdlSyntaxError) as raised:
            syntax.parse_module("design d\nscreen S {}\n")
        self.assertIn("a design file is not a module", raised.exception.message)
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "d.pdl").write_text("design d\nscreen S {}\n", encoding="utf-8")
            with self.assertRaises(PdlSyntaxError) as raised:
                syntax.parse_module('module m\nimport "d.pdl"\n', root / "m.pdl")
            self.assertIn("a design file is not a module", raised.exception.message)

    def test_a_module_keeps_note_as_a_name(self):
        module = syntax.parse_module('module m\nRecord passive { note: Text }\ntext { Record.note "비고" }\n')
        self.assertEqual(module.entities[0].field_labels, {"note": "비고"})
        with self.assertRaises(PdlSyntaxError):
            syntax.parse_module('module m\nRecord passive { note: Text }\ntext { Record note "x" }\n')


STOCK = (
    "module stock\npermission ViewStock\nactor Keeper grants ViewStock\nexternal Scanner\n"
    "Item key (id) passive { id: Text }\nLevel : {Low, High}\nderive Fill of Item from Level mixed Mixed\n"
    "Shelf passive { item: Item, level: Level }\n"
    'unknown value count_cycle { label "재고 실사 주기" source "회의록" provisional "매주" verified yes }\n'
    'text { module "재고" Item "품목" ViewStock "재고 조회" }\n'
)
ORDERS = (
    "module orders\nactor Clerk\nItem key (id) passive { id: Text, price: Money }\n"
    "Flow : {Draft, Sent} init Draft final {Sent}\nFlow.Tries : 0..2\n"
    "Flow.Send @Clerk {\nFlow = Draft => Flow' = Sent\nelse reject\n}\n"
    'text { module "주문" Item.price "가격" Flow "주문 상태" Flow.Send "발송" }\n'
)
COUNTER = (
    "design counter\nscreen Board @ViewStock, Clerk, Scanner {\n"
    "shows Item.id, Item.price, Level, Fill, Flow, Tries\ntriggers Flow.Send\nassuming count_cycle\n}\n"
    'text { design "계산대" Board "현황판" note "한 화면에 모은다." Board.Flow.Send note "단추로 실행한다." }\n'
)


class DesignTest(unittest.TestCase):
    def definition(self, folder: str, **files: str) -> Path:
        root = Path(folder)
        for name, text in files.items():
            (root / f"{name}.pdl").write_text(text, encoding="utf-8")
        return root

    def findings(self, design: str, **files: str) -> list[tuple[str, str]]:
        with tempfile.TemporaryDirectory() as folder:
            root = self.definition(folder, counter=design, **files)
            _, findings = compile_text(design, root / "counter.pdl")
            self.assertTrue(all(finding.blocking and finding.level == "poc" for finding in findings))
            return [(finding.kind, finding.message) for finding in findings]

    def test_a_screen_names_what_any_module_of_the_definition_defines(self):
        self.assertEqual(self.findings(COUNTER, stock=STOCK, orders=ORDERS), [])

    def test_a_link_to_a_name_that_no_module_defines_is_a_hole(self):
        for statement, part in (
            ("screen S @Ghost {}", "Ghost that opens screen S is neither an actor nor a permission"),
            ("screen S @time {}", "time that opens screen S is neither an actor nor a permission"),
            ("screen S { shows Item.weight }", "Item.weight shown by screen S is not a field"),
            ("screen S { shows Ghost.id }", "Ghost.id shown by screen S is not a field"),
            ("screen S { shows Item.id.length }", "Item.id.length shown by screen S is not a field"),
            ("screen S { shows Ghost }", "Ghost shown by screen S is not defined"),
            ("screen S { triggers Flow.Cancel }", "Flow.Cancel triggered by screen S is not an event of a machine"),
            ("screen S { triggers Level.Send }", "Level.Send triggered by screen S is not an event of a machine"),
            ("screen S { assuming ghost }", "assumption ghost of screen S is not declared as unknown"),
        ):
            found = self.findings(f"design counter\n{statement}\n", stock=STOCK, orders=ORDERS)
            self.assertEqual(found, [("UNDEFINED", part)], statement)

    def test_a_repeated_screen_link_or_file_name_is_a_hole(self):
        design = "design counter\nscreen S { shows Level, Level\ntriggers Flow.Send }\nscreen S {}\n"
        found = self.findings(design, stock=STOCK, orders=ORDERS)
        self.assertEqual(
            found,
            [("DUPLICATE", "screen S lists Level twice"), ("DUPLICATE", "screen S is already defined on line 2")],
        )
        for other in (STOCK.replace("module stock", "module counter"), "design counter\n"):
            found = self.findings("design counter\n", stock=other)
            self.assertEqual(found, [("DUPLICATE", "design counter shares its name with another file of the product definition")])

    def test_a_file_beside_the_design_that_cannot_be_read_leaves_the_links_unchecked(self):
        with tempfile.TemporaryDirectory() as folder:
            root = self.definition(folder, counter=COUNTER, stock=STOCK, broken="module broken\nS : {A\n")
            (root / "binary.pdl").write_bytes(b"\xff\xfe")
            _, findings = compile_text(COUNTER, root / "counter.pdl")
            message = "the links are not checked, because broken.pdl, binary.pdl beside this design cannot be read as a product definition file"
            self.assertEqual([(finding.kind, finding.message) for finding in findings], [("MISSING", message)])

    def test_a_design_file_needs_its_path(self):
        parsed, findings = compile_text(COUNTER)
        self.assertIsNone(parsed)
        self.assertEqual([finding.kind for finding in findings], ["SYNTAX"])
        self.assertIn("needs its path", findings[0].message)

    def test_a_design_file_changes_no_finding_of_a_module(self):
        with tempfile.TemporaryDirectory() as folder:
            root = self.definition(folder, stock=STOCK, orders=ORDERS)
            alone = [compile_text(text, root / f"{name}.pdl")[1] for name, text in (("stock", STOCK), ("orders", ORDERS))]
            self.definition(folder, counter=COUNTER)
            beside_design = [compile_text(text, root / f"{name}.pdl")[1] for name, text in (("stock", STOCK), ("orders", ORDERS))]
            self.assertEqual(alone, beside_design)

    def test_the_design_document_names_each_link_and_the_module_that_defines_it(self):
        with tempfile.TemporaryDirectory() as folder:
            root = self.definition(folder, counter=COUNTER, stock=STOCK, orders=ORDERS)
            design, findings = compile_text(COUNTER, root / "counter.pdl")
            assert isinstance(design, Design)
            korean = render_design(design, beside(root / "counter.pdl"), findings)
            english = render_design(design, beside(root / "counter.pdl"), findings, "en")
        self.assertTrue(korean.startswith("# 계산대\n\n## 현황판 (Board)\n\n한 화면에 모은다. (가정: 재고 실사 주기)\n"))
        for row in (
            "| 재고 조회 권한을 가진 계정 | 재고 | - |",
            "| Clerk | 주문 | - |",
            "| 품목의 가격 | 주문 | - |",
            "| Fill | 재고 | - |",
            "| 주문 상태의 '발송' | 주문 | 단추로 실행한다. |",
        ):
            self.assertIn(row, korean)
        self.assertTrue(english.startswith("# counter\n\n## Board\n\n한 화면에 모은다. (assumption: 재고 실사 주기)\n"))
        for row in ("| anyone holding ViewStock | stock | - |", "| Item.price | orders | - |", "| Flow.Send | orders | 단추로 실행한다. |"):
            self.assertIn(row, english)
        self.assertIn("### Triggered events", english)

    def test_the_command_line_builds_a_design_file_with_its_definition_or_alone(self):
        with tempfile.TemporaryDirectory() as folder:
            root = self.definition(folder, counter=COUNTER, stock=STOCK, orders=ORDERS)
            output = root / "build"
            printed = io.StringIO()
            with contextlib.redirect_stdout(printed):
                self.assertEqual(main(["build", str(root), "--output", str(output)]), 0)
                self.assertEqual(main(["check", str(root / "counter.pdl")]), 0)
                self.assertEqual(main(["consistency", str(root)]), 0)
            self.assertIn("counter: design checked", printed.getvalue())
            self.assertIn("2 modules and 1 design files compared, 0 inconsistencies", printed.getvalue())
            self.assertNotIn("UNREFERENCED", printed.getvalue())
            self.assertEqual(sorted(path.name for path in output.iterdir()), ["counter.md", "orders.md", "stock.md"])
            (root / "counter.pdl").write_text("design counter\nscreen S { shows Ghost }\n", encoding="utf-8")
            printed = io.StringIO()
            with contextlib.redirect_stdout(printed):
                self.assertEqual(main(["build", str(root / "counter.pdl"), "--output", str(output)]), 1)
                self.assertEqual(main(["build", str(root / "counter.pdl"), "--output", str(output), "--draft"]), 1)
                self.assertEqual(main(["check", str(root / "counter.pdl"), "--format", "json"]), 1)
            self.assertIn("counter: design has holes\ncounter: build failed", printed.getvalue())
            self.assertIn("- UNDEFINED: Ghost shown by screen S is not defined", (output / "counter.draft.md").read_text(encoding="utf-8"))
            self.assertIn('"key": "UNDEFINED:S/Ghost"', printed.getvalue())


MEMBERSHIP = """
module membership
permission Approve, Read
actor Dealer
actor Manager grants Approve, Read
Notice passive {
    title: Text
}
M : {General, Applied, Partner} init General final {Partner}
M.Apply @Dealer {
    M = General => M' = Applied
    else reject
}
M.Grant @Approve {
    M = Applied => M' = Partner
    else reject
}
screen Notices of Notice shows Notice.title @Read
text {
    Approve "파트너 승인"
}
"""


class PermissionTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in check(parse_module(text))]

    def test_an_event_or_a_screen_names_a_permission_that_actors_grant(self):
        moved = "screen Notices is written in a module, which a later release refuses, so move it to a design file"
        self.assertEqual(self.findings(MEMBERSHIP), [("DEPRECATED", moved)])
        self.assertEqual([(f.blocking, f.level) for f in check(parse_module(MEMBERSHIP))], [(False, "")])
        ungranted = MEMBERSHIP.replace("actor Manager grants Approve, Read", "actor Manager")
        self.assertEqual(self.findings(ungranted), [("DEPRECATED", moved)])

    def test_a_name_that_is_not_declared_is_undefined(self):
        for old, new in (
            ("grants Approve, Read", "grants Approve, Read, Edit"),
            ("M.Grant @Approve", "M.Grant @Edit"),
            ("M = Applied => M' = Partner", "M = Applied => M' = Partner @Edit"),
            ("@Read", "@Edit"),
        ):
            kinds = [kind for kind, _ in self.findings(MEMBERSHIP.replace(old, new))]
            self.assertIn("UNDEFINED", kinds, new)

    def test_a_permission_that_nothing_in_the_definition_requires_is_a_note(self):
        unused = parse_module(MEMBERSHIP.replace(" @Read", ""))
        self.assertNotIn("UNREFERENCED", [f.kind for f in check(unused)])
        findings = compare([(Path("membership.pdl"), unused)])
        self.assertEqual(
            [(f.kind, f.blocking, f.line, f.message) for f in findings],
            [("UNREFERENCED", False, 3, "permission Read is not required by any event, clause, or screen of the product definition")],
        )
        self.assertEqual(compare([(Path("membership.pdl"), parse_module(MEMBERSHIP))]), [])

    def test_a_use_in_any_file_of_the_definition_keeps_a_name_referenced(self):
        declaring = parse_module(
            "module a\npermission View\nactor X\nE passive { f: Text }\n"
            'unknown value u { provisional "1" source "s" verified yes }\n'
        )
        files = [(Path("a.pdl"), declaring)]
        self.assertEqual([f.key for f in compare(files)], ["UNREFERENCED:View", "UNREFERENCED:u"])
        redeclaring = parse_module("module b\npermission View\n")
        self.assertEqual([f.key for f in compare([*files, (Path("b.pdl"), redeclaring)])], ["UNREFERENCED:View", "UNREFERENCED:u"])
        using = parse_module(
            "module b\npermission View\nE passive { f: Text }\nscreen S of E shows E.f @View\n"
            'unknown value u { provisional "1" source "s" verified yes }\ninv i: all e in E: e = e assuming u\n'
        )
        self.assertEqual([f.kind for f in compare([*files, (Path("b.pdl"), using)])], ["REDECLARED"])
        design = syntax.parse("design d\nscreen S @View {\nshows E.f\nassuming u\n}\n")
        assert isinstance(design, Design)
        self.assertEqual(compare(files, [(Path("d.pdl"), design)]), [])

    def test_an_event_that_a_permission_causes_and_no_screen_triggers_is_a_note(self):
        module = parse_module(
            "module a\npermission Approve\nactor Clerk\nexternal Hook\nM : {A, B, C} init A final {C}\n"
            "M.Go @Approve {\nM = A => M' = B\nelse reject\n}\n"
            "M.End {\nM = B => M' = C @Clerk, Approve\nM = A => M' = C @Hook\nelse reject\n}\n"
            "M.Skip @Clerk {\nM = A => M' = C\nelse reject\n}\n"
        )
        files = [(Path("a.pdl"), module)]
        self.assertEqual(compare(files), [])
        empty, partial, full = (
            syntax.parse(f"design d\nscreen S @Approve {{ {links} }}\n")
            for links in ("", "triggers M.Go", "triggers M.Go, M.End")
        )
        assert isinstance(empty, Design) and isinstance(partial, Design) and isinstance(full, Design)
        self.assertEqual(
            [(f.kind, f.blocking, f.line, f.key, f.message) for f in compare(files, [(Path("d.pdl"), empty)])],
            [
                ("UNTRIGGERED", False, 7, "UNTRIGGERED:M/Go", "no screen triggers M.Go, which a permission causes"),
                ("UNTRIGGERED", False, 11, "UNTRIGGERED:M/End", "no screen triggers M.End, which a permission causes"),
            ],
        )
        self.assertEqual([f.key for f in compare(files, [(Path("d.pdl"), partial)])], ["UNTRIGGERED:M/End"])
        self.assertEqual(compare(files, [(Path("d.pdl"), full)]), [])
        self.assertEqual(kind_level("UNTRIGGERED"), "")

    def test_a_design_screen_is_defined_once_and_shares_no_name_with_a_concept(self):
        module = parse_module("module a\nE passive { f: Text }\nS : {A, B}\nscreen Old of E shows E.f\n")
        first = syntax.parse("design d\nscreen Board {}\nscreen S {}\nscreen Old {}\n")
        second = syntax.parse("design e\nscreen Board {}\n")
        assert isinstance(first, Design) and isinstance(second, Design)
        findings = compare([(Path("a.pdl"), module)], [(Path("d.pdl"), first), (Path("e.pdl"), second)])
        self.assertEqual(
            [(f.kind, f.path.name, f.message) for f in findings],
            [
                ("INCONSISTENT", "d.pdl", "S is a design screen here and a enum at a.pdl:3"),
                ("INCONSISTENT", "d.pdl", "Old is a design screen here and a screen at a.pdl:4"),
                ("INCONSISTENT", "e.pdl", "design screen Board differs from d.pdl:2: a product definition defines a screen once"),
            ],
        )

    def test_only_a_single_actor_grants(self):
        for statement in ("actor Dealer, Manager grants Approve", "external Hook grants Approve"):
            with self.assertRaises(PdlSyntaxError, msg=statement):
                parse_module(MEMBERSHIP.replace("actor Manager grants Approve, Read", statement))

    def test_the_document_names_who_holds_a_permission(self):
        module = parse_module(MEMBERSHIP)
        korean = render(module, check(module))
        self.assertIn("(주체: 파트너 승인 권한을 가진 계정)", korean)
        self.assertIn("  - 부여하는 주체: Manager", korean)
        english = render(module, check(module), "en")
        self.assertIn("(actor: anyone holding Approve)", english)
        self.assertIn("  - Required by: Notices", english)
        self.assertEqual(to_text(parse_module(to_text(module))), to_text(module))

    def test_modules_compare_their_permissions(self):
        modules = [
            (Path("a.pdl"), parse_module("module a\npermission Approve\n")),
            (Path("b.pdl"), parse_module("module b\nactor Approve\n")),
        ]
        self.assertEqual([f.kind for f in compare(modules) if f.blocking], ["INCONSISTENT"])


RECOGNITION = """
module recognition
actor Staff
Recognition : {Requested, Done, Failed} init Requested final {Done, Failed}
Recognition.Finish @Staff {
    Recognition = Requested => Recognition' = Done
    else ignore
}
Recognition.Expire @time {
    Recognition = Requested => Recognition' = Failed as expire
    else ignore
}
text {
    Recognition.Expire.expire after "요청 후 10분"
}
"""
UNLIMITED = "happens as time passes but gives no time limit, so tag the clause and give it after in the text block"


class TimeActorTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in unraced(check(parse_module(text)))]

    def test_time_causes_a_transition_without_a_declaration(self):
        self.assertEqual(self.findings(RECOGNITION), [])
        beside = RECOGNITION.replace("@time {", "@time, Staff {")
        self.assertEqual(self.findings(beside), [])
        clause = RECOGNITION.replace("@time {", "@Staff {").replace("Failed as expire", "Failed @time as expire")
        self.assertEqual(self.findings(clause), [])

    def test_a_transition_of_time_needs_a_time_limit(self):
        unlimited = RECOGNITION.replace('    Recognition.Expire.expire after "요청 후 10분"\n', "")
        findings = unraced(check(parse_module(unlimited)))
        self.assertEqual(
            [(f.kind, f.line, f.level, f.blocking, f.message) for f in findings],
            [("MISSING", 10, "poc", True, f"Requested -> Failed on Expire {UNLIMITED}")],
        )
        beside = unlimited.replace("@time {", "@Staff, time {")
        self.assertEqual(self.findings(beside), [("MISSING", f"Requested -> Failed on Expire {UNLIMITED}")])

    def test_a_clause_of_time_is_reported_once_for_every_instance_and_state(self):
        text = (
            "module m\nexternal Hook\nPhoto key (id) passive { id: Text }\nscope Photo 2\n"
            "Recognition of Photo : {Requested, Retrying, Failed} init Requested final {Failed}\n"
            "Recognition.Retry @Hook {\nRecognition = Requested => Recognition' = Retrying\nelse ignore\n}\n"
            "Recognition.Expire @time {\nRecognition in {Requested, Retrying} => Recognition' = Failed\nelse ignore\n}\n"
        )
        missing = [(f.kind, f.line, f.message) for f in check(parse_module(text)) if f.kind == "MISSING"]
        self.assertEqual(missing, [("MISSING", 11, f"Requested -> Failed on Expire {UNLIMITED}")])

    def test_nothing_else_takes_the_name_time(self):
        message = "time is the reserved actor for the passing of time, so nothing else takes the name"
        for statement in (
            "actor time",
            "external Hook, time",
            "permission time",
            "action time",
            "term time",
            "time : {A, B}",
            "time passive { id: Text }",
            "time : {A, B} init A final {B}",
            "const time: 1..2",
            'unknown value time { provisional "1" source "s" verified yes }',
        ):
            with self.assertRaises(PdlSyntaxError, msg=statement) as raised:
                parse_module(f"module m\n{statement}\n")
            self.assertEqual((raised.exception.line, raised.exception.message), (2, message), statement)
        self.assertEqual(self.findings("module m\nE passive { time: Timestamp }\n"), [])

    def test_time_is_not_a_declared_actor(self):
        for text in (
            "module m\nactor X\naction Do\nR {}\npermit time Do R\n",
            "module m\nactor X\naction Do by (time)\nR {}\npermit X Do R\n",
            MEMBERSHIP.replace("@Read", "@time"),
        ):
            self.assertIn("UNDEFINED", [kind for kind, _ in self.findings(text)], text)

    def test_the_document_names_the_passing_of_time(self):
        module = parse_module(RECOGNITION.replace("@time {", "@time, Staff {"))
        korean = render(module, check(module))
        self.assertIn("(주체: 시간 경과, Staff) (제한 시간: 요청 후 10분)", korean)
        english = render(module, check(module), "en")
        self.assertIn("(actor: the passing of time, Staff) (time limit: 요청 후 10분)", english)

    def test_time_prints_back_unchanged(self):
        for text in (RECOGNITION, RECOGNITION.replace("Failed as expire", "Failed @time, Staff as expire")):
            printed = to_text(parse_module(text))
            self.assertIn("@time", printed)
            self.assertEqual(to_text(parse_module(printed)), printed)


class ReferenceTest(unittest.TestCase):
    def test_the_reference_command_prints_the_packaged_reference(self):
        import contextlib
        import io

        from pdl.cli import main
        from pdl.reference import reference

        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            self.assertEqual(main(["reference"]), 0)
        self.assertEqual(output.getvalue(), reference())

    def test_build_reads_a_directory_and_reports_an_unreadable_file(self):
        import contextlib
        import io
        import tempfile

        from pdl.cli import main
        from pdl.reference import reference

        example = reference().split("## Complete example", 1)[1].split("```", 2)[1]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "plans").mkdir()
            (root / "plans" / "door.pdl").write_text(example, encoding="utf-8")
            output = io.StringIO()
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(output):
                self.assertEqual(main(["build", str(root / "plans"), "--output", str(root / "build")]), 0)
                self.assertEqual(main(["build", str(root / "missing.pdl"), "--output", str(root / "build")]), 1)
            self.assertTrue((root / "build" / "door.md").is_file())
            self.assertIn("missing.pdl: cannot read the file", output.getvalue())

    def test_compile_text_returns_a_syntax_error_as_a_finding(self):
        from pdl.checks import compile_text

        module, findings = compile_text("module m\nS : {A\n")
        self.assertIsNone(module)
        self.assertEqual([(f.kind, f.line, f.key, f.blocking) for f in findings], [("SYNTAX", 2, "SYNTAX:", True)])
        self.assertNotIn("line 2", findings[0].message)
        module, findings = compile_text("module m\nactor X\naction Do\nR {}\n")
        self.assertIsNotNone(module)
        self.assertEqual([f.key for f in findings], ["UNCOVERED:X/Do/R"])

    def test_check_prints_json_and_writes_nothing(self):
        import contextlib
        import io
        import json
        import tempfile

        from pdl.cli import main

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "m.pdl").write_text("module m\nactor X\naction Do\nR {}\n", encoding="utf-8")
            (root / "bad.pdl").write_text("module bad\nS : {A\n", encoding="utf-8")
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                self.assertEqual(main(["check", str(root), "--format", "json", "--output", str(root / "build")]), 1)
            reported = json.loads(output.getvalue())
            self.assertEqual(
                [(Path(f["path"]).name, f["line"], f["kind"], f["key"]) for f in reported],
                [("bad.pdl", 2, "SYNTAX", "SYNTAX:"), ("m.pdl", 3, "UNCOVERED", "UNCOVERED:X/Do/R")],
            )
            self.assertEqual(reported[1]["witness"], {"assignment": {}, "path": [], "steps": [], "orders": []})
            self.assertIsNone(reported[1]["narrative"])
            self.assertEqual(reported[1]["subject"], ["X", "Do", "R"])
            self.assertFalse((root / "build").exists())
            text = io.StringIO()
            with contextlib.redirect_stdout(text):
                main(["check", str(root / "bad.pdl")])
            self.assertEqual(text.getvalue(), f"{root / 'bad.pdl'}:2: HOLE SYNTAX unexpected end of input\n")

    def test_the_complete_example_of_the_reference_builds_clean(self):
        from pdl.reference import reference

        example = reference().split("## Complete example", 1)[1].split("```", 2)[1]
        findings = check(syntax.parse_module(example))
        self.assertEqual([f for f in findings if f.blocking], [])

    def test_the_pair_entity_example_of_the_reference_builds_clean(self):
        from pdl.reference import reference

        section = reference().split("## Instances and paths", 1)[1].split("## Permissions", 1)[0]
        example = next(block for block in section.split("```")[1::2] if "key (photo, version)" in block)
        context = "module m\nactor Reviewer\nPhoto passive {}\nModelVersion passive {}\n"
        events = (
            "Decision.Reject @Reviewer {\nDecision = Pending => Decision' = Rejected\nelse reject\n}\n"
            "Decision.Reopen @Reviewer {\nDecision = Rejected => Decision' = Pending\nelse reject\n}\n"
        )
        self.assertEqual(check(syntax.parse_module(context + example + events)), [])


class ConsistencyTest(unittest.TestCase):
    def kinds(self, *texts: str) -> Counter:
        modules = [(Path(f"m{number}.pdl"), parse_module(text)) for number, text in enumerate(texts)]
        return Counter((f.kind, f.blocking) for f in compare(modules))

    def test_modules_that_agree_or_list_other_slices_pass(self):
        first = "module a\nDoc key (id) {\nid: Text\ntitle: Text\n}\nS : {On, Off}\n"
        second = "module b\nDoc key (id) {\nid: Text\nauthor: Text\n}\nS : {Off, On}\n"
        self.assertEqual(self.kinds(first, second), Counter())

    def test_enum_values_that_differ_are_a_conflict(self):
        self.assertEqual(
            self.kinds("module a\nS : {On, Off}\n", "module b\nS : {On, Off, Hold}\n"),
            Counter({("INCONSISTENT", True): 1}),
        )

    def test_a_field_type_or_key_that_differs_is_a_conflict(self):
        base = "module a\nDoc key (id) {\nid: Text\ntitle: Text\n}\n"
        other_type = "module b\nDoc key (id) {\nid: Text\ntitle: Day\n}\n"
        other_key = "module b\nDoc key (title) {\nid: Text\ntitle: Text\n}\n"
        self.assertEqual(self.kinds(base, other_type), Counter({("INCONSISTENT", True): 1}))
        self.assertEqual(self.kinds(base, other_key), Counter({("INCONSISTENT", True): 1}))

    def test_an_optional_mark_on_a_computed_value_that_differs_is_a_conflict(self):
        derive = "module %s\nPhoto passive {}\nRun passive { photo: Photo }\nderive Picked of Run : %s from Run\n"
        self.assertEqual(self.kinds(derive % ("a", "Photo"), derive % ("b", "Photo")), Counter())
        self.assertEqual(self.kinds(derive % ("a", "Photo"), derive % ("b", "Photo?")), Counter({("INCONSISTENT", True): 1}))

    def test_one_name_in_two_categories_is_a_conflict_unless_one_is_a_term(self):
        entity = "module a\nDoc key (id) {\nid: Text\n}\n"
        self.assertEqual(self.kinds(entity, "module b\nDoc : {On, Off}\n"), Counter({("INCONSISTENT", True): 1}))
        self.assertEqual(self.kinds(entity, "module b\nterm Doc\n"), Counter())
        self.assertEqual(self.kinds("module b\nterm Doc\n", entity), Counter())

    def test_a_label_that_differs_is_only_a_note(self):
        self.assertEqual(
            self.kinds('module a\nS : {On, Off}\ntext { S "상태" }\n', 'module b\nS : {On, Off}\ntext { S "현황" }\n'),
            Counter({("LABEL_DIFFERS", False): 1}),
        )

    def test_an_unknown_that_differs_between_modules(self):
        unknown = 'module %s\nunknown value a { label "%s" provisional "%s" source "s" }\n'
        redeclared = Counter({("REDECLARED", False): 1})
        self.assertEqual(self.kinds(unknown % ("x", "기준", "1"), unknown % ("y", "기준", "1")), redeclared)
        elsewhere = (unknown % ("y", "기준", "1")).replace('source "s"', 'source "t"')
        self.assertEqual(self.kinds(unknown % ("x", "기준", "1"), elsewhere), redeclared)
        self.assertEqual(
            self.kinds(unknown % ("x", "기준", "1"), unknown % ("y", "기준", "2")), Counter({("INCONSISTENT", True): 1})
        )
        self.assertEqual(
            self.kinds(unknown % ("x", "기준", "1"), unknown % ("y", "한도", "1")),
            redeclared + Counter({("LABEL_DIFFERS", False): 1}),
        )

    def test_an_unknown_shared_through_import_is_not_redeclared(self):
        import tempfile

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "common.pdl").write_text('module common\nunknown value a { provisional "1" source "s" }\n', encoding="utf-8")
            modules = [
                (root / name, parse_module(f'module {name[0]}\nimport "common.pdl"\n', root / name)) for name in ("x.pdl", "y.pdl")
            ]
            self.assertEqual(compare(modules), [])

    def test_an_omitted_flag_agrees_with_no(self):
        unknown = 'module %s\nunknown value a { label "x" provisional "1" source "s"%s }\n'
        self.assertEqual(
            self.kinds(unknown % ("x", ""), unknown % ("y", " verified no open no")), Counter({("REDECLARED", False): 1})
        )

    def test_constants_fixed_fields_and_grants_are_compared(self):
        self.assertEqual(
            self.kinds("module a\nconst c : 1..3\n", "module b\nconst c : 1..4\n"), Counter({("INCONSISTENT", True): 1})
        )
        fixed = "module a\nDoc {\nowner: Text fixed\n}\n"
        self.assertEqual(self.kinds(fixed, "module b\nDoc {\nowner: Text\n}\n"), Counter({("INCONSISTENT", True): 1}))
        grants = "module a\npermission p\npermission q\nactor X grants %s\n"
        unused = {("UNREFERENCED", False): 2}
        self.assertEqual(
            self.kinds(grants % "p", (grants % "q").replace("module a", "module b")), Counter({("INCONSISTENT", True): 1, **unused})
        )
        self.assertEqual(self.kinds(grants % "p", "module b\nactor X\n"), Counter(unused))

    def test_passive_flags_and_action_scopes_may_differ(self):
        self.assertEqual(self.kinds("module a\nDoc passive {}\n", "module b\nDoc {}\n"), Counter())
        actor = "module %s\nactor X\nDoc {}\nFile {}\naction Edit by (X) on (%s)\n"
        self.assertEqual(self.kinds(actor % ("a", "Doc"), actor % ("b", "Doc, File")), Counter())

    def test_the_command_reads_a_directory(self):
        import tempfile
        from contextlib import redirect_stdout
        from io import StringIO

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "a.pdl").write_text("module a\nS : {On, Off}\n", encoding="utf-8")
            (root / "b.pdl").write_text("module b\nS : {On}\n", encoding="utf-8")
            with redirect_stdout(StringIO()) as output:
                clean = check_consistency([root])
            self.assertFalse(clean)
            self.assertIn("INCONSISTENT", output.getvalue())
            self.assertIn("2 modules compared, 1 inconsistencies", output.getvalue())

    def test_a_conflict_carries_a_key_built_from_its_name(self):
        modules = [
            (Path("a.pdl"), parse_module("module a\nS : {On, Off}\n")),
            (Path("b.pdl"), parse_module("module b\nS : {On}\n")),
            (Path("c.pdl"), parse_module("module c\nS : {Off}\n")),
        ]
        findings = compare(modules)
        self.assertEqual([finding.subject for finding in findings], [("S",), ("S",)])
        self.assertEqual([finding.key for finding in findings], ["INCONSISTENT:S", "INCONSISTENT:S#2"])


def pairs(assignment: dict[str, str]) -> str:
    return ", ".join(f"{name}={value}" for name, value in sorted(assignment.items()))


class FindingIdentityTest(unittest.TestCase):
    def test_keys_are_unique_within_a_module(self):
        repeated = UNCOVERED_LIBRARY + "permit Librarian Lend LoanRecord: LoanState = Lost\n" * 2
        for number, text in enumerate((LIBRARY, UNCOVERED_LIBRARY, repeated, GUARDED, CROSS_MACHINES, SHOP, SHOP + GOLD_ONLY, LOGIN)):
            with self.subTest(case=number):
                keys = [finding.key for finding in check(parse_module(text))]
                self.assertTrue(all(keys))
                self.assertEqual(len(keys), len(set(keys)))
        keys = [finding.key for finding in check(parse_module(repeated))]
        self.assertIn("UNDEFINED:Librarian/Lend/LoanRecord/LoanState/Lost", keys)
        self.assertIn("UNDEFINED:Librarian/Lend/LoanRecord/LoanState/Lost#2", keys)

    def test_blank_lines_move_a_finding_but_keep_its_key(self):
        for number, text in enumerate((UNCOVERED_LIBRARY, CROSS_MACHINES, SHOP)):
            with self.subTest(case=number):
                before = check(parse_module(text))
                after = check(parse_module("\n\n\n" + text))
                self.assertTrue(before)
                self.assertEqual([(f.key, f.subject) for f in after], [(f.key, f.subject) for f in before])
                self.assertEqual([f.line for f in after], [f.line + 3 for f in before])

    def test_an_uncovered_guard_carries_the_first_combination_it_prints(self):
        text = "module m\nC : {X, Y, Z}\n" + GUARDED.replace("module m\n", "").replace("G = On", "G = On & C = X").replace(
            "M = A & G = Off => M' = C\n", ""
        )
        [finding] = [f for f in check(parse_module(text)) if f.kind == "UNCOVERED"]
        self.assertEqual(finding.subject, ("M", "A", "Go"))
        self.assertEqual(finding.key, "UNCOVERED:M/A/Go")
        assert finding.witness is not None
        self.assertEqual(finding.witness.assignment, {"C": "X", "G": "Off"})
        self.assertEqual(finding.witness.path, [])
        self.assertTrue(finding.message.startswith(f"A on Go has no outcome when {pairs(finding.witness.assignment)}; "))

    def test_a_violated_invariant_carries_its_path_and_values(self):
        [finding] = [f for f in check(parse_module(CROSS_MACHINES)) if f.kind == "INVARIANT_VIOLATED"]
        self.assertEqual(finding.subject, ("done_needs_ok",))
        assert finding.witness is not None
        self.assertEqual(finding.witness.path, ["P: Fail", "T: Finish"])
        self.assertEqual(finding.witness.assignment, {"P": "Bad", "T": "Done"})
        printed = f"fails after: {' -> '.join(finding.witness.path)} ({pairs(finding.witness.assignment)})"
        self.assertTrue(finding.message.endswith(printed))


class RenderTest(unittest.TestCase):
    def render_library(self, language: str = "ko") -> str:
        module = parse_module(LIBRARY)
        return render(module, check(module), language)

    def test_the_library_fixture_builds_without_a_blocking_finding(self):
        self.assertEqual(blocking_kinds(LIBRARY), Counter())

    def test_permission_matrix_and_rationale_are_rendered(self):
        document = self.render_library()
        self.assertIn("## 권한 규칙", document)
        self.assertIn("- 사서: 대출 기록 기록 수정 조건부(대출 상태), 대출 기록 연장 허용, 대출 기록 대출 처리 조건부(창구 상태)", document)
        self.assertIn("- 이용자 계정: 대출 기록 연장 조건부(대출 상태)", document)
        self.assertIn("  - 근거: 분실 처리한 기록은 고칠 수 없다.", document)
        self.assertIn("# 도서관 대출 규칙", document)
        self.assertLess(document.index("## 권한 규칙"), document.index("## 부록"))
        self.assertLess(document.index("### 권한 요약"), len(document))

    def test_a_summary_too_large_to_enumerate_follows_the_rule_effects(self):
        text = "module m\nS : {A, B}\nactor X\naction Do\nR {}\npermit X Do R: S = A\npermit X Do R: S = B\n"
        module = parse_module(text)
        with mock.patch("pdl.checks.worlds", side_effect=static_only):
            document = render(module, check(module))
        self.assertIn("- X: R Do 허용", document)

    def test_assumptions_are_marked_on_the_lines_that_depend_on_them(self):
        document = self.render_library()
        self.assertEqual(document.count("(가정: 연장 횟수 제한)"), 1)
        self.assertIn("(가정: 기록을 고치는 주체)", document)
        self.assertIn("(미결 있음: 월 점검을 시작하는 주체)", document)
        self.assertNotIn("(가정: 월 점검을 시작하는 주체)", document)
        self.assertIn(
            "- 대출 상태가 '대출 중'일 때, 이용자 계정은 대출 기록을 연장할 수 있다. (가정: 연장 횟수 제한)",
            document,
        )

    def test_monthly_flow_is_cyclic_and_runs_per_reader_and_month(self):
        document = self.render_library()
        self.assertIn("점검은 이용자별, 월별로 따로 진행되며 매달 반복된다.", document)
        self.assertIn("- 끝나지 않고 처음 상태로 돌아가며 반복되는 흐름", document)
        self.assertNotIn("- 끝:", document)
        self.assertNotIn("--> [*]", document)

    def test_assumption_must_name_a_declared_unknown(self):
        text = "module m\nactor X\naction Do\nR {}\npermit X Do R assuming nothing"
        self.assertEqual(blocking_kinds(text), Counter({"UNDEFINED": 1}))

    def test_terms_and_field_notes_are_rendered(self):
        document = self.render_library()
        self.assertIn("- 연장: 회원이 반납 기한을 늦추는 행위다.", document)
        self.assertIn("lent_on (대출일): Day - 책을 빌려 간 날이다.", document)
        self.assertIn("대출 한 건이다. 책 한 권마다 한 건이 생긴다.", document)

    def test_rules_become_korean_sentences_with_the_right_particles(self):
        document = self.render_library()
        self.assertIn("- 창구 상태가 '열림'일 때, 사서는 대출 기록을 대출 처리할 수 있다.", document)
        self.assertIn("- 사서는 대출 기록을 연장할 수 있다.", document)
        self.assertIn("- 대출 상태가 '반납됨'일 때, 이용자 계정은 대출 기록을 연장할 수 없다.", document)
        self.assertIn(
            "- 대출 상태가 '대출 중'일 때, 사서는 대출 기록을 기록 수정할 수 있다. 이때 수정 사유를 입력해야 한다.",
            document,
        )
        self.assertIn("- 대출 상태가 '분실'일 때, 누구도 대출 기록을 기록 수정할 수 없다.", document)

    def test_rules_become_english_sentences(self):
        document = self.render_library("en")
        self.assertIn("- When DeskStatus is Open, Librarian may Lend LoanRecord.", document)
        self.assertIn("- When LoanState is Lost, anyone may not EditRecord LoanRecord.", document)

    def test_time_rule_is_rendered(self):
        document = self.render_library("en")
        self.assertIn("LoanRecord.due_month = next(month_of(LoanRecord.lent_on))", document)

    def test_monthly_workflow_is_rendered_with_labels(self):
        document = self.render_library()
        self.assertIn("## 업무 흐름: 월별 대출 점검", document)
        self.assertIn(
            "- '준비 중' 상태에서 '월 점검 시작'이 일어나면 '점검 중' 상태가 된다. "
            "(주체: 사서) (미결 있음: 월 점검을 시작하는 주체)",
            document,
        )
        self.assertIn("- '마감' 상태에서 '다시 열기'가 일어나면 '준비 중' 상태가 된다. (주체: 서고 시스템)", document)
        self.assertIn("- 위에 적은 경우가 아니면 다음 사건은 받아들이지 않는다: '다시 열기' (가정: 흐름에 적지 않은 사건의 처리)", document)
        self.assertIn("  - 근거: 매달 점검이 시작되면 사서가 기록을 살핀다.", document)
        self.assertIn('    state "마감" as Closed', document)

    def test_mixed_state_is_a_derived_status_and_lists_are_screens(self):
        document = self.render_library()
        self.assertIn("## 상태 판정 규칙", document)
        self.assertIn(
            "- 이용자 상태는 이용자에 속한 대출 기록들의 대출 상태가 모두 같으면 그 값이고, 서로 다르면 '혼합'이다.",
            document,
        )
        self.assertIn("  - 근거: 이용자의 대출 기록마다 상태가 다를 수 있다.", document)
        self.assertIn("## 화면", document)
        self.assertIn("- 대출 목록은 이용자 상태, 목록 구분을 보여 준다.", document)
        self.assertIn("- 대출 상세는 대출 기록의 대출 상태, 대출 기록의 대출일을 보여 준다.", document)
        self.assertNotIn("- 혼합 상태:", document)
        self.assertIn("| 목록 구분 (ListGroup) | Lending (대출), Returning (반납) |", document)

    def test_unverified_assumption_is_listed(self):
        document = self.render_library()
        assumptions, _, rest = document.partition("## 미결 항목")
        open_items = rest.split("\n## ")[0]
        self.assertIn("## 확인이 필요한 가정", assumptions)
        self.assertIn("| 연장 횟수 제한 | 한 건당 한 번만 연장할 수 있다 | 도서관 규정집 3쪽 |", assumptions)
        self.assertNotIn("| 월 점검을 시작하는 주체 |", assumptions)
        self.assertIn("| 월 점검을 시작하는 주체 | 사서가 시작한다 | 운영 회의록 |", open_items)
        self.assertNotIn("| 기록을 고치는 주체 |", document)

    def test_machine_is_rendered_as_a_diagram(self):
        module = parse_module(COVERED_MACHINE)
        document = render(module, check(module))
        self.assertIn("stateDiagram-v2", document)
        self.assertIn("A --> B: Go\n", document)
        self.assertIn("B --> [*]", document)

    def test_a_state_named_like_a_mermaid_keyword_gets_another_id_in_the_diagram(self):
        text = (
            "module m\nexternal Ext\nM : {Default, Note, Done} init Default final {Done}\n"
            "M.Go @Ext {\n    M = Default => M' = Note\n    M = Note => M' = Done\n}\n"
            "text {\n    M.Default \"처음 배치\"\n}\n"
        )
        module = parse_module(text)
        diagram = render(module, check(module)).split("```mermaid\n")[1].split("```")[0]
        self.assertIn('    state "처음 배치" as Default_\n', diagram)
        self.assertIn('    state "Note" as Note_\n', diagram)
        self.assertIn("    [*] --> Default_\n", diagram)
        self.assertIn("    Default_ --> Note_: Go\n", diagram)
        self.assertIn("    Done --> [*]\n", diagram)

    SENT_CODE = (
        "module m\nactor Guest\nInput : {Right, Wrong}\n"
        "Code : {Idle, Sent, Voided, Done} init Idle final {Done}\nWait : {Ready, Waiting} init Ready cyclic\n"
        "Code.Send @Guest {\n"
        "    Code in {Idle, Voided} & Wait = Ready => Code' = Sent & Wait' = Waiting\n"
        "    Code = Sent & Wait = Ready => Wait' = Waiting\n"
        "    else reject\n}\n"
        "Code.Enter @Guest {\n"
        "    Code = Sent & Input = Right => Code' = Done\n"
        "    Code = Sent & Input = Wrong => Code' = Voided\n"
        "    else reject\n}\n"
        "Code.Expire @time {\n    Code = Sent => Code' = Voided\n    else ignore\n}\n"
        "Wait.Open @time {\n    Wait = Waiting => Wait' = Ready\n    else ignore\n}\n"
        "text {\n"
        "    Guest \"로그인 전 사용자\"\n    Input \"입력값\"\n    Input.Right \"맞음\"\n    Input.Wrong \"틀림\"\n"
        "    Code \"인증번호\"\n    Code.Send \"발송\"\n    Code.Enter \"입력\"\n    Code.Expire \"만료\"\n"
        "    Wait \"재발송 대기\"\n    Wait.Ready \"재발송 가능\"\n    Wait.Waiting \"대기 중\"\n    Wait.Open \"대기 종료\"\n"
        "}\n"
    )

    def diagrams(self, text: str) -> list[str]:
        module = parse_module(text)
        return [part.split("```")[0] for part in render(module, check(module)).split("```mermaid\n")[1:]]

    def test_the_clauses_between_two_states_share_one_arrow_with_a_line_each(self):
        code = self.diagrams(self.SENT_CODE)[0]
        self.assertEqual(code.count("    Sent --> Voided:"), 1)
        self.assertIn("    Sent --> Voided: 입력 [입력값 '틀림']<br/>만료\n", code)
        self.assertIn("    Sent --> Done: 입력 [입력값 '맞음']\n", code)

    def test_an_event_that_leaves_a_state_for_one_state_shows_no_conditions(self):
        code = self.diagrams(self.SENT_CODE)[0]
        self.assertIn("    Sent --> Sent: 발송\n", code)
        self.assertIn("    Idle --> Sent: 발송\n", code)

    def test_clauses_of_one_event_that_reach_one_state_share_a_line_without_conditions(self):
        text = self.SENT_CODE.replace("Code = Sent & Input = Wrong => Code' = Voided", "Code = Sent & Input = Wrong => Code' = Done")
        code = self.diagrams(text)[0]
        self.assertIn("    Sent --> Done: 입력\n", code)

    def test_the_label_names_only_the_conditions_that_rule_out_the_clauses_leading_elsewhere(self):
        text = (
            "module m\nactor Guest\nInput : {Right, Wrong}\n"
            "Code : {Sent, Voided, Done} init Sent final {Done}\nCode.Tries : 0..5\n"
            "Code.Enter @Guest {\n"
            "    Code = Sent & Input = Wrong & Tries < 4 => Tries' = Tries + 1\n"
            "    Code = Sent & Input = Wrong & Tries >= 4 => Code' = Voided\n"
            "    Code = Voided & Input = Right => Code' = Done\n"
            "    else reject\n}\n"
            "text {\n    Input \"입력한 인증번호\"\n    Input.Right \"일치\"\n    Input.Wrong \"불일치\"\n"
            "    Code.Tries \"오입력 횟수\"\n    Code.Enter \"인증번호 입력\"\n}\n"
        )
        code = self.diagrams(text)[0]
        self.assertIn("    Sent --> Sent: 인증번호 입력 [오입력 횟수 4보다 작음]\n", code)
        self.assertIn("    Sent --> Voided: 인증번호 입력 [오입력 횟수 4 이상]\n", code)

    def test_a_formula_that_tells_clauses_apart_is_numbered_and_listed_under_the_diagram(self):
        text = self.SENT_CODE.replace("Input = Right => Code' = Done", "(Input = Right | Wait = Ready) => Code' = Done").replace(
            "Input = Wrong => Code' = Voided", "!(Input = Right | Wait = Ready) => Code' = Voided"
        )
        module = parse_module(text)
        document = render(module, check(module))
        self.assertIn("    Sent --> Done: 입력 [조건 1]\n", document)
        self.assertIn("    Sent --> Voided: 입력 [조건 1 아님]<br/>만료\n", document)
        self.assertIn("- 조건 1: `입력값 = '맞음' ∨ 재발송 대기 = '재발송 가능'`\n", document)
        english = render(module, check(module), "en")
        self.assertIn("    Sent --> Voided: Enter [not Condition 1]<br/>Expire\n", english)
        self.assertIn("- Condition 1: `Input = 'Right' ∨ Wait = 'Ready'`\n", english)

    GATE = (
        "module m\nactor Guest\nGate : {Up, Down}\nMode : {On, Off}\nInput : {Right, Wrong}\nRetry : {Yes, No}\n"
        "Door : {Open, Shut} init Open cyclic\n"
        "Door.Check @Guest {\n"
        "    Gate = Up & Mode = Off => Door' = Shut\n"
        "    Gate = Up & Mode = On & Input = Right => Door' = Open\n"
        "    Gate = Up & Mode = On & Input = Wrong & (Retry = Yes | Mode = Off) => Door' = Open\n"
        "    Gate = Up & Mode = On & Input = Wrong & !(Retry = Yes | Mode = Off) => Door' = Shut\n"
        "    else ignore\n}\n"
        "text {\n"
        "    Mode \"모드\"\n    Mode.On \"켜짐\"\n    Mode.Off \"꺼짐\"\n    Input \"입력\"\n    Input.Right \"맞음\"\n    Input.Wrong \"틀림\"\n"
        "    Retry \"재시도\"\n    Retry.Yes \"예\"\n    Door.Open \"열림\"\n    Door.Shut \"닫힘\"\n    Door.Check \"확인\"\n"
        "}\n"
    )

    def test_an_event_with_three_clauses_from_a_state_names_a_decision_table_under_the_diagram(self):
        module = parse_module(self.GATE)
        document = render(module, check(module))
        self.assertIn("    Open --> Shut: 확인 (판정표 1)\n    Shut --> Shut: 확인 (판정표 1)\n", document)
        self.assertIn("    Shut --> Open: 확인 (판정표 1)\n", document)
        self.assertIn(
            "```\n\n판정표 1: '열림', '닫힘'에서 '확인'\n\n"
            "| 모드 | 입력 | 조건 1 | 다음 상태 |\n|---|---|---|---|\n"
            "| '꺼짐' | - | - | 닫힘 |\n| '켜짐' | '맞음' | - | 열림 |\n"
            "| '켜짐' | '틀림' | 성립 | 열림 |\n| '켜짐' | '틀림' | 불성립 | 닫힘 |\n\n- 처음: 열림\n",
            document,
        )
        self.assertIn("- 조건 1: `재시도 = '예' ∨ 모드 = '꺼짐'`\n", document)
        english = render(module, check(module), "en")
        self.assertIn("    Open --> Shut: Check (Decision table 1)\n", english)
        self.assertIn(
            "Decision table 1: Check in Open, Shut\n\n| Mode | Input | Condition 1 | Next state |\n|---|---|---|---|\n"
            "| = 'Off' | - | - | Shut |\n",
            english,
        )
        self.assertIn("| = 'On' | = 'Wrong' | no | Shut |\n", english)

    def test_an_event_with_two_clauses_from_a_state_keeps_its_conditions_on_the_arrows(self):
        text = self.GATE.replace("    Gate = Up & Mode = Off => Door' = Shut\n", "").replace(
            "Input = Wrong & (Retry = Yes | Mode = Off) => Door' = Open\n", "Input = Wrong & Retry = Yes & Mode = Off => Door' = Open\n"
        ).replace("    Gate = Up & Mode = On & Input = Wrong & !(Retry = Yes | Mode = Off) => Door' = Shut\n", "")
        module = parse_module(text)
        document = render(module, check(module))
        self.assertNotIn("판정표", document)
        self.assertIn("    Open --> Open: 확인\n", document)

    def test_sources_whose_clauses_differ_get_a_decision_table_each(self):
        text = self.GATE.replace("Gate = Up & Mode = Off =>", "Door = Open & Gate = Up & Mode = Off =>").replace(
            "    else ignore\n", "    Door = Shut & Gate = Up & Mode = Off => Door' = Open\n    else ignore\n"
        )
        tables = decision_tables(parse_module(text).machines[0])
        self.assertEqual([(event, sources) for event, sources, _ in tables], [("Check", ["Open"]), ("Check", ["Shut"])])

    def test_a_comparison_with_a_bare_value_reads_as_equal_to_it(self):
        locked = self.diagrams((CASES / "login" / "login.pdl").read_text(encoding="utf-8"))[0]
        self.assertIn("    Active --> Locked: 로그인 실패 [연속 실패 횟수 잠금까지의 실패 횟수와 같음]\n", locked)

    def test_conditions_contradict_when_their_values_or_bounds_cannot_meet(self):
        values = {"A", "B", "C"}
        self.assertTrue(contradicts(Atom("x", "=", "A"), Atom("x", "=", "B"), values))
        self.assertFalse(contradicts(Atom("x", "=", "A"), Atom("y", "=", "B"), values))
        self.assertTrue(contradicts(InSet("x", ["A", "B"]), Atom("x", "=", "C"), values))
        self.assertTrue(contradicts(Atom("x", "=", "A"), Not(InSet("x", ["A", "B"])), values))
        self.assertTrue(contradicts(Not(InSet("x", ["A", "B"])), Atom("x", "=", "B"), values))
        self.assertFalse(contradicts(Atom("x", "!=", "A"), Atom("x", "!=", "B"), values))
        self.assertTrue(contradicts(Atom("n", "<", "4"), Atom("n", ">=", "4"), values))
        self.assertTrue(contradicts(Atom("n", "<", "2"), Not(Atom("n", "<", "3")), values))
        self.assertFalse(contradicts(Atom("n", "<", "4"), Atom("n", ">=", "2"), values))
        self.assertTrue(contradicts(Atom("n", "<", "limit"), Atom("n", "=", "limit"), values))
        self.assertFalse(contradicts(Atom("n", "<", "limit"), Atom("n", "=", "other"), values))
        self.assertFalse(contradicts(InSet("x", ["A"]), Atom("x", "<", "4"), values))
        either = Or([Atom("x", "=", "A"), Atom("y", "=", "B")])
        self.assertTrue(contradicts(Not(either), either, values))
        self.assertFalse(contradicts(either, Atom("x", "=", "A"), values))

    def test_a_clause_that_no_condition_contradicts_is_told_apart_by_every_condition_that_it_lacks(self):
        mine = [Atom("p", "=", "A"), Atom("n", ">=", "limit")]
        self.assertEqual(distinguishing(mine, [[Atom("p", "=", "A"), Atom("n", "<", "2")]], set()), [mine[1]])
        self.assertEqual(distinguishing(mine, [[Atom("p", "=", "B")], [Atom("p", "=", "A")]], {"A", "B"}), mine)

    def test_a_state_that_an_event_of_another_machine_sets_gets_an_arrow_from_the_states_its_guard_allows(self):
        wait = self.diagrams(self.SENT_CODE)[1]
        self.assertEqual(wait.count("    Ready --> Waiting: 인증번호의 '발송'\n"), 1)
        self.assertNotIn("Waiting --> Waiting", wait)

    def test_a_state_that_an_unguarded_event_sets_gets_an_arrow_from_every_other_state(self):
        text = self.SENT_CODE.replace("Code = Sent & Wait = Ready => Wait' = Waiting", "Code = Sent => Wait' = Waiting")
        wait = self.diagrams(text)[1]
        self.assertIn("    Ready --> Waiting: 인증번호의 '발송'\n", wait)
        self.assertNotIn("Waiting --> Waiting", wait)

    def test_a_change_to_every_instance_gets_arrows_from_the_states_its_request_requires_of_those_instances(self):
        flow = self.diagrams((CASES / "requests" / "requests.pdl").read_text(encoding="utf-8"))[0]
        self.assertIn("    Done --> Waiting: '선택 작업 재개'\n", flow)
        self.assertNotIn("Running --> Waiting", flow)

    def test_the_list_names_a_value_once_when_a_clause_sets_it_under_two_conditions(self):
        text = (CASES / "requests" / "requests.pdl").read_text(encoding="utf-8").replace(
            "=> all t in Task: t.picked = Yes => t.Flow' = Waiting",
            "=> (all t in Task: t.picked = Yes => t.Flow' = Waiting) & (all t in Task: t.picked = No => t.Flow' = Waiting)",
        )
        module = parse_module(text)
        self.assertIn("- 다른 사건이 변경: '선택 작업 재개' -> 대기\n", render(module, check(module)))

    def test_a_rule_names_the_fields_of_its_entity_by_their_labels(self):
        module = parse_module(PORTAL)
        document = render(module, check(module))
        self.assertIn("- 포털이 '제약사 포털'일 때, 제약사 대표 담당자는 AI 분류 세션을 생성할 수 있다.", document)
        self.assertIn(
            "- 포털이 'CSO 포털'이고 `∃ p ∈ EDI 사진 : p의 세션 = 이 AI 분류 세션 ∧ p의 보낸 포털 = 'CSO 포털'` 조건이 성립할 때,"
            " 법인 CSO는 AI 분류 세션을 생성할 수 있다.",
            document,
        )
        self.assertIn(
            "- `¬(포털 = 'CSO 포털' ∧ (∃ p ∈ EDI 사진 : p의 세션 = 이 AI 분류 세션 ∧ p의 보낸 포털 = 'CSO 포털'))` 조건이 성립할 때,"
            " 법인 CSO는 AI 분류 세션을 생성할 수 없다.",
            document,
        )

    def test_a_conjunction_inside_a_condition_reads_as_separate_conditions(self):
        text = (
            "module m\nactor X\naction Do\nR {}\nA : {On, Off}\nB : {On, Off}\n"
            "pred both(): A = On & B != Off\npermit X Do R: both()\nforbid X Do R: !both()\n"
            "text {\n    A \"첫 스위치\"\n    B \"둘째 스위치\"\n    A.On \"켜짐\"\n    B.Off \"꺼짐\"\n}\n"
        )
        module = parse_module(text)
        document = render(module, check(module))
        self.assertIn("- 첫 스위치가 '켜짐'이고 둘째 스위치가 '꺼짐'이 아닐 때, X는 R을 Do할 수 있다.", document)
        self.assertIn("- `¬(첫 스위치 = '켜짐' ∧ 둘째 스위치 ≠ '꺼짐')` 조건이 성립할 때, X는 R을 Do할 수 없다.", document)

    def test_a_particle_follows_the_sound_of_the_last_letter(self):
        cases = {
            "법인 CSO": False,
            "OCR": True,
            "EDI": False,
            "이벤트 10": True,
            "단계 2": False,
            "eum": False,
            "'요청됨'": True,
            "예약 (Booking)": True,
            "": False,
        }
        for text, expected in cases.items():
            with self.subTest(text=text):
                self.assertEqual(has_final_consonant(text), expected)


PORTAL = """module m
actor Master
actor Cso
action Start by (Master, Cso) on (Session)
Portal : {PharmaPortal, CsoPortal}
Session key (id) {
    id: Text
    portal: Portal fixed
}
Photo key (id) {
    id: Text
    session: Session fixed
    sent: Portal fixed
}
scope Session 1
scope Photo 2
permit Master Start Session: this.portal = PharmaPortal
permit Cso Start Session: this.portal = CsoPortal & (some p in Photo: p.session = this & p.sent = CsoPortal)
forbid Cso Start Session: !(this.portal = CsoPortal & (some p in Photo: p.session = this & p.sent = CsoPortal))
forbid Master Start Session: this.portal = CsoPortal
text {
    Master "제약사 대표 담당자"
    Cso "법인 CSO"
    Start "AI 분류 세션 생성"
    Session "AI 분류 세션"
    Session.portal "포털"
    Photo "EDI 사진"
    Photo.session "세션"
    Photo.sent "보낸 포털"
    Portal.PharmaPortal "제약사 포털"
    Portal.CsoPortal "CSO 포털"
}
"""

LEVELED = (
    "module m\nexternal Ext\nM : {A, B} init A final {B}\nM.Go @Ext {\nM = A => M' = B\n}\n"
    "unknown value v { provisional \"1\" source \"s\"%s }\n"
)


class LevelTest(unittest.TestCase):
    def reached(self, text: str) -> str:
        from pdl.checks import achieved

        return achieved([finding.level for finding in check(parse_module(text))])

    def test_each_kind_of_hole_bounds_the_level_a_module_reaches(self):
        self.assertEqual(self.reached(LEVELED % " verified yes"), "confirmed")
        self.assertEqual(self.reached(LEVELED % ""), "usable")
        self.assertEqual(self.reached((LEVELED % "").replace('source "s"', "")), "logical")
        self.assertEqual(self.reached((LEVELED % "") + "M.Stop @Ext {\n}\n"), "poc")
        self.assertEqual(self.reached((LEVELED % "").replace("M' = B", "M' = Z")), "")

    def test_the_required_level_decides_which_findings_block(self):
        gap = (LEVELED % " verified yes") + "M.Stop @Ext {\n}\n"
        for require, blocking in (("poc", []), ("logical", ["UNHANDLED"]), ("confirmed", ["UNHANDLED"])):
            findings = check(parse_module(gap), require)
            self.assertEqual([f.kind for f in findings if f.blocking], blocking, msg=require)
        unverified = check(parse_module(LEVELED % ""), "confirmed")
        self.assertEqual([(f.kind, f.level, f.blocking) for f in unverified], [("UNVERIFIED", "confirmed", True)])

    def test_the_document_states_the_level_it_reaches(self):
        module = parse_module(LEVELED % "")
        self.assertIn("기획 수준: 실사용 가능", render(module, check(module)))
        self.assertIn("Definition level: usable", render(module, check(module), "en"))

    def test_build_writes_a_document_for_the_required_level(self):
        import json
        import tempfile
        from contextlib import redirect_stdout
        from io import StringIO

        from pdl.cli import main

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "m.pdl"
            source.write_text((LEVELED % "") + "M.Stop @Ext {\n}\n", encoding="utf-8")
            output = root / "build"
            with redirect_stdout(StringIO()) as printed:
                self.assertEqual(main(["build", str(source), "--output", str(output)]), 1)
            self.assertIn("m: reaches poc", printed.getvalue())
            self.assertFalse((output / "m.md").exists())
            with redirect_stdout(StringIO()):
                self.assertEqual(main(["build", str(source), "--output", str(output), "--require", "poc"]), 0)
            self.assertIn("기획 수준: PoC 가능(기획에 모순이나 빠진 정의 없음)", (output / "m.md").read_text(encoding="utf-8"))
            with redirect_stdout(StringIO()) as printed:
                main(["check", str(source), "--format", "json"])
            records = json.loads(printed.getvalue())
            self.assertEqual([(r["kind"], r["level"], r["blocking"]) for r in records], [("UNHANDLED", "logical", True), ("UNVERIFIED", "confirmed", False)])


LABELS = (
    "module labels\n\nactor Labeler\n"
    "Label : {Pending, Reviewed} init Pending final {Reviewed}\n"
    "Label.Review @Labeler {\nLabel = Pending => Label' = Reviewed\nelse ignore\n}\n"
    'text {\nLabel "라벨"\nLabel.Reviewed "검수됨"\n}\n'
)
AUDIT = (
    'module audit\nimport "labels.pdl"\nactor Auditor\n'
    "Audit : {Open, Passed} init Open final {Passed}\n"
    "Audit.Pass @Auditor {\nAudit = Open & Label = Reviewed => Audit' = Passed\nelse reject\n}\n"
)
POSE_LABELS = (
    "module pose_labels\nactor Labeler, Reviewer\nPhoto key (id) passive {\nid: Text\n}\nscope Photo 2\n"
    "PoseLabeling of Photo : {Pending, Labeled, Reviewed} init Pending final {Reviewed}\n"
    "PoseLabeling.Label @Labeler {\nPoseLabeling = Pending => PoseLabeling' = Labeled\nelse ignore\n}\n"
    "PoseLabeling.Review @Reviewer {\nPoseLabeling = Labeled => PoseLabeling' = Reviewed\nelse ignore\n}\n"
)
POSE_AUDIT = (
    'module pose_audit\nimport "pose_labels.pdl"\nactor Auditor\n'
    "Audit of Photo : {Open, Passed} init Open final {Passed}\n"
    "Audit.Pass @Auditor {\nAudit = Open & this.PoseLabeling = Reviewed => Audit' = Passed\nelse reject\n}\n"
)


class ImportedMachineTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, **files: str) -> Module:
        for name, content in files.items():
            (self.root / f"{name}.pdl").write_text(content, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def findings(self, text: str, **files: str) -> list[tuple[str, tuple[str, ...]]]:
        return [(f.kind, f.subject) for f in check(self.parse(text, **files))]

    def test_a_guard_reads_an_imported_machine_and_the_module_builds_clean(self):
        self.assertEqual(self.findings(AUDIT, labels=LABELS), [])
        run = "run both: Label = Pending & Audit = Open -> Label.Review, Audit.Pass -> Label = Reviewed & Audit = Passed\n"
        self.assertEqual(self.findings(AUDIT + run + "fair Label.Review\n", labels=LABELS), [])
        self.assertEqual(self.findings(AUDIT.replace("Label = Reviewed", "Label = Done"), labels=LABELS)[0][0], "UNDEFINED")

    def test_an_invariant_over_an_instance_of_an_imported_machine_is_checked(self):
        holds = "inv passed_is_reviewed: all p in Photo: p.Audit = Passed => p.PoseLabeling = Reviewed\n"
        self.assertEqual(self.findings(POSE_AUDIT + holds, pose_labels=POSE_LABELS), [])
        fails = "inv passed_is_labeled: all p in Photo: p.Audit = Passed => p.PoseLabeling = Labeled\n"
        findings = check(self.parse(POSE_AUDIT + fails, pose_labels=POSE_LABELS))
        self.assertEqual([(f.kind, f.path, f.line) for f in findings], [("INVARIANT_VIOLATED", None, 9)])
        self.assertIsNotNone(findings[0].witness)
        self.assertEqual(
            findings[0].witness.path if findings[0].witness else [],
            ["Photo1.PoseLabeling: Label", "Photo1.PoseLabeling: Review", "Photo1.Audit: Pass"],
        )

    def test_an_imported_guard_reads_the_fields_of_its_instance(self):
        fielded = POSE_LABELS.replace("id: Text\n", "id: Text\nkind: Kind fixed\n")
        fielded = fielded.replace("scope Photo", "Kind : {Portrait, Group}\nscope Photo")
        guarded = fielded.replace("PoseLabeling = Labeled =>", "PoseLabeling = Labeled & this.kind = Portrait =>")
        portrait = "inv portrait_only: all p in Photo: p.Audit = Passed => p.kind = Portrait\n"
        self.assertEqual(self.findings(POSE_AUDIT + portrait, pose_labels=guarded), [("TRAP", ("Photo1.Audit", "Open"))])
        self.assertEqual({f.kind for f in check(parse_module(guarded))}, {"TRAP"})
        self.assertEqual([kind for kind, _ in self.findings(POSE_AUDIT + portrait, pose_labels=fielded)], ["INVARIANT_VIOLATED"])

    def test_a_state_guarded_by_a_state_the_imported_machine_never_reaches_is_unreachable(self):
        labels = LABELS.replace("{Pending, Reviewed} init Pending final {Reviewed}", "{Pending, Reviewed, Gone} init Pending final {Reviewed, Gone}")
        audit = AUDIT.replace("Label = Reviewed", "Label = Gone")
        self.assertEqual(self.findings(audit, labels=labels), [("UNREACHABLE", ("Audit", "Passed"))])
        self.assertEqual([f.kind for f in check(parse_module(labels))], ["UNREACHABLE"])

    def test_the_holes_of_an_imported_machine_stay_with_the_file_that_declares_it(self):
        labels = LABELS.replace("Label.Review @Labeler", "Label.Review").replace("{Pending, Reviewed}", "{Pending, Reviewed, Lost}")
        labels = labels.replace("else ignore", "else ignore assuming open_rule")
        labels += 'unknown value open_rule { provisional "1" source "s" }\nLabel.Tries : 0..1\n'
        labels += "Label.Retry @Labeler {\nLabel = Pending => Tries' = Tries + 1\nLabel = Lost & this.flag = On => ignore\n}\n"
        self.assertEqual(self.findings(AUDIT, labels=labels), [])
        own = Counter(f.kind for f in check(parse_module(labels)))
        self.assertEqual(own, Counter({"OWNERLESS": 1, "UNREACHABLE": 1, "TRAP": 1, "UNDEFINED": 1, "OVERFLOW": 1, "UNVERIFIED": 1}))

    def test_an_imported_machine_that_nothing_reads_changes_nothing(self):
        common = "module common\nS : {On, Off}\nactor X\n"
        noisy = common + "const n : 1..3\nNoise : {A, B} init A cyclic\nNoise.C : 0..n\nNoise.Go {\nNoise = A => Noise' = B\n}\n"
        text = 'module m\nimport "common.pdl"\naction Do\nR {}\npermit X Do R: S = On\n'
        plain = check(self.parse(text, common=common))
        module = self.parse(text, common=noisy)
        self.assertEqual([(f.kind, f.message) for f in check(module)], [(f.kind, f.message) for f in plain])
        self.assertEqual([f.kind for f in plain], ["UNCOVERED"])
        pruned = without_unread_imports(module)
        self.assertEqual((pruned.machines, pruned.constants), ([], []))
        self.assertEqual([machine.name for machine in module.machines], ["Noise"])

    def test_a_computed_value_names_an_imported_machine_without_checking_it(self):
        text = POSE_AUDIT.replace("module pose_audit", "module pose_total") + "derive Total of Photo : Int from PoseLabeling\n"
        module = self.parse(text.replace("Audit.Pass", "Audit.Skip").replace("this.PoseLabeling = Reviewed", "Audit = Open"), pose_labels=POSE_LABELS)
        self.assertEqual([machine.name for machine in without_unread_imports(module).machines], ["Audit"])
        self.assertEqual(check(module), [])
        missing = self.parse(text.replace("from PoseLabeling", "from Missing"))
        self.assertEqual([f.kind for f in check(missing)], ["UNDEFINED"])

    def test_a_module_cannot_change_an_imported_machine(self):
        (self.root / "labels.pdl").write_text(LABELS, encoding="utf-8")
        for statement in ("Label.Review @Auditor {\nLabel = Pending => ignore\n}\n", "Label.Drop @Auditor {\n}\n", "Label.Tries : 0..2\n"):
            with self.subTest(statement=statement), self.assertRaises(PdlSyntaxError) as raised:
                self.parse(AUDIT + statement)
            self.assertIn("because the machine is imported and a module changes only the machines it declares", raised.exception.message)
            self.assertEqual(raised.exception.line, 9)
        with self.assertRaises(PdlSyntaxError) as raised:
            self.parse(AUDIT + "Missing.Tries : 0..2\n")
        self.assertEqual(raised.exception.message, "counter Tries is declared before its machine Missing")

    def test_a_machine_name_shared_with_an_imported_file_is_a_duplicate(self):
        findings = check(self.parse(AUDIT + "Label : {X} init X final {X}\n", labels=LABELS))
        self.assertEqual([f.kind for f in findings if f.kind == "DUPLICATE"], ["DUPLICATE"])
        self.assertIn("(line 9 and line 4 of labels.pdl)", findings[0].message)
        self.assertIn("UNDEFINED", [f.kind for f in findings], "the guard reads the machine that the module declares")

    def test_the_scope_of_the_importing_module_wins(self):
        fails = "inv passed_is_labeled: all p in Photo: p.Audit = Passed => p.PoseLabeling = Labeled\n"
        imported = check(self.parse(POSE_AUDIT + fails, pose_labels=POSE_LABELS))
        self.assertIn("Photo2.PoseLabeling=Pending", imported[0].message)
        own = self.parse(POSE_AUDIT + "scope Photo 1\n" + fails)
        self.assertEqual((own.scopes, own.scope_lines), ({"Photo": 1}, {"Photo": 9}))
        self.assertNotIn("Photo2", check(own)[0].message)

    def test_a_constant_that_an_imported_guard_reads_arrives(self):
        limits = LOGIN.replace("module m", "module limits")
        module = self.parse('module m\nimport "limits.pdl"\nprop locks: reachable Login = Locked\n', limits=limits)
        self.assertEqual(check(module), [])
        self.assertEqual([constant.name for constant in without_unread_imports(module).constants], ["limit"])

    def test_a_named_condition_of_an_imported_guard_is_expanded_where_it_is_declared(self):
        labels = LABELS.replace("Label.Review @", "pred open(): Label = Pending\nLabel.Review @").replace("Label = Pending =>", "open() =>")
        self.assertEqual(self.findings(AUDIT, labels=labels), [])

    def test_an_imported_named_condition_reads_the_imported_machine(self):
        labels = LABELS.replace("Label.Review @", "pred open(): Label = Pending\nfun label(): Label\nLabel.Review @")
        uses = AUDIT + "prop p: always open() | label() = Reviewed\n"
        self.assertEqual(self.findings(uses, labels=labels), [])
        plain = self.parse(AUDIT + "prop p: always Label = Pending | Label = Reviewed\n", labels=labels)
        self.assertEqual(self.parse(uses, labels=labels).assertions, plain.assertions)
        broken = self.findings(AUDIT + "prop p: always open()\n", labels=labels)
        self.assertEqual([kind for kind, *_ in broken], ["ASSERTION_FAILED"])

    def test_a_named_condition_travels_through_an_import_of_an_import(self):
        labels = LABELS.replace("Label.Review @", "pred open(): Label = Pending\nLabel.Review @")
        (self.root / "middle.pdl").write_text('module middle\nimport "labels.pdl"\n', encoding="utf-8")
        uses = AUDIT.replace('import "labels.pdl"', 'import "middle.pdl"') + "prop p: always open() | Label = Reviewed\n"
        self.assertEqual(self.findings(uses, labels=labels), [])

    def test_an_imported_named_condition_keeps_its_name_and_its_lines(self):
        labels = LABELS.replace("Label.Review @", "pred open(): Label = Pending\nLabel.Review @")
        clash = self.findings(AUDIT + "pred open(): Audit = Open\n", labels=labels)
        self.assertEqual([kind for kind, _ in clash], ["DUPLICATE"])
        typo = LABELS.replace("Label.Review @", "pred open(): Label = = Pending\nLabel.Review @")
        with self.assertRaises(PdlSyntaxError) as raised:
            self.parse(AUDIT + "prop p: always open() | Label = Reviewed\n", labels=typo)
        self.assertEqual((raised.exception.path, raised.exception.line), ((self.root / "labels.pdl").resolve(), 5))

    def test_a_file_imported_through_two_paths_brings_its_machine_once(self):
        (self.root / "labels.pdl").write_text(LABELS, encoding="utf-8")
        (self.root / "b.pdl").write_text('module b\nimport "labels.pdl"\n', encoding="utf-8")
        (self.root / "c.pdl").write_text('module c\nimport "labels.pdl"\n', encoding="utf-8")
        module = self.parse(AUDIT.replace('import "labels.pdl"', 'import "b.pdl"\nimport "c.pdl"'))
        self.assertEqual([machine.name for machine in module.machines], ["Audit", "Label"])
        self.assertEqual(check(module), [])

    def test_labels_of_an_imported_machine_survive_and_the_importing_module_can_replace_them(self):
        module = self.parse(AUDIT, labels=LABELS)
        imported = module.machines[1]
        self.assertEqual((imported.label, imported.state_labels), ("라벨", {"Reviewed": "검수됨"}))
        relabeled = self.parse(AUDIT + 'text {\nLabel "검수 라벨"\nLabel.Review "검수"\n}\n')
        imported = relabeled.machines[1]
        self.assertEqual((imported.label, imported.event_labels), ("검수 라벨", {"Review": "검수"}))

    def test_the_document_leaves_out_the_imported_machine_and_shows_its_labels(self):
        module = self.parse(AUDIT, labels=LABELS)
        document = render(module, check(module))
        self.assertIn("## 업무 흐름: Audit", document)
        self.assertNotIn("업무 흐름: 라벨", document)
        self.assertNotIn("Pending --> Reviewed", document)
        self.assertIn("라벨이 '검수됨'일 때 'Pass'가 일어나면", document)

    def test_the_assumptions_of_a_file_apply_once_one_of_its_machines_is_included(self):
        mode = LABELS.replace("actor Labeler\n", "actor Labeler\nMode : {Fast, Slow}\n").replace("Label = Pending =>", "Label = Pending & Mode = Fast =>")
        fast = "inv passed_is_fast: Audit = Passed => Mode = Fast\n"
        self.assertEqual(self.findings(AUDIT + fast, labels=mode), [("INVARIANT_VIOLATED", ("passed_is_fast",))])
        assumed = mode + "assume fast_only: Mode = Fast\n"
        module = self.parse(AUDIT + fast, labels=assumed)
        self.assertEqual(check(module), [])
        self.assertEqual([premise.name for premise in without_unread_imports(module).premises], ["fast_only"])
        document = render(module, check(module))
        self.assertNotIn("fast_only", document)
        self.assertNotIn("## 전제", document)

    def test_an_imported_assumption_brings_the_machines_it_reads(self):
        lock = "Lock : {Off, On} init Off cyclic\nLock.Toggle @Labeler {\nLock = Off => Lock' = On\nLock = On => Lock' = Off\n}\n"
        labels = LABELS + lock + "assume locked_review: Label = Reviewed => Lock = On\n"
        module = self.parse(AUDIT, labels=labels)
        pruned = without_unread_imports(module)
        self.assertEqual(([machine.name for machine in pruned.machines], [p.name for p in pruned.premises]), (["Audit", "Label", "Lock"], ["locked_review"]))
        self.assertEqual(check(module), [])

    def test_the_assumptions_of_a_file_whose_machines_nothing_reads_stay_out(self):
        mode = LABELS.replace("actor Labeler\n", "actor Labeler\nMode : {Fast, Slow}\n") + "assume fast_only: Mode = Fast\n"
        audit = AUDIT.replace("Audit = Open & Label = Reviewed", "Audit = Open") + "inv passed_is_fast: Audit = Passed => Mode = Fast\n"
        module = self.parse(audit, labels=mode)
        self.assertEqual([(f.kind, f.subject) for f in check(module)], [("INVARIANT_VIOLATED", ("passed_is_fast",))])
        self.assertEqual(without_unread_imports(module).premises, [])

    def test_a_hole_in_an_imported_assumption_stays_with_its_file(self):
        mode = LABELS.replace("actor Labeler\n", "actor Labeler\nMode : {Fast, Slow}\n")
        mode += 'unknown value fast_rule { provisional "1" source "s" }\n'
        for hole in ("assume broken: Mode = Medium\n", "assume fast: Mode = Fast\nassume slow: Mode = Slow\n", "assume fast: Mode = Fast assuming fast_rule\n"):
            with self.subTest(hole=hole):
                self.assertNotEqual(check(parse_module(mode + hole)), [])
                self.assertEqual(self.findings(AUDIT, labels=mode + hole), [])
        clash = check(self.parse(AUDIT + "assume slow: Mode = Slow\n", labels=mode + "assume fast: Mode = Fast\n"))
        self.assertEqual([(f.kind, f.path, f.line) for f in clash], [("CONTRADICTION", None, 9)])

    def test_assumptions_of_two_imported_files_that_clash_are_reported_at_the_import(self):
        (self.root / "common.pdl").write_text("module common\nMode : {Fast, Slow}\n", encoding="utf-8")
        flow = 'module %s\nimport "common.pdl"\nactor P%s\n%s : {X, Y} init X final {Y}\n%s.Go @P%s {\n%s = X => %s\' = Y\nelse ignore\n}\nassume %s: Mode = %s\n'
        first = flow % ("a", "a", "A", "A", "a", "A", "A", "a_fast", "Fast")
        second = flow % ("b", "b", "B", "B", "b", "B", "B", "b_slow", "Slow")
        main = (
            'module m\nimport "a.pdl"\nimport "b.pdl"\nactor Q\nM : {Open, Done} init Open final {Done}\n'
            "M.Finish @Q {\nM = Open & A = Y & B = Y => M' = Done\nelse reject\n}\n"
        )
        findings = check(self.parse(main, a=first, b=second))
        self.assertEqual([(f.kind, f.path, f.line, f.blocking) for f in findings], [("CONTRADICTION", None, 2, True)])
        self.assertEqual(findings[0].message, "the assumptions of a.pdl and b.pdl that the imported machines bring cannot hold together")
        self.assertEqual([check(parse_module(text, self.root / f"{name}.pdl")) for name, text in (("a", first), ("b", second))], [[], []])

    def test_an_assumption_name_shared_with_an_imported_file_is_a_duplicate(self):
        mode = LABELS.replace("actor Labeler\n", "actor Labeler\nMode : {Fast, Slow}\n") + "assume fast: Mode = Fast\n"
        findings = check(self.parse(AUDIT + "assume fast: Mode = Fast\n", labels=mode))
        self.assertEqual([f.kind for f in findings], ["DUPLICATE"])
        self.assertIn("(line 9 and line 14 of labels.pdl)", findings[0].message)

    def test_a_flattened_module_prints_the_imported_machine_and_reads_back(self):
        module = self.parse(AUDIT, labels=LABELS)
        printed = to_text(module, imports=False)
        self.assertIn("Label : {Pending, Reviewed} init Pending final {Reviewed}\nLabel.Review @Labeler {", printed)
        self.assertEqual(to_text(parse_module(printed)), printed)

    def test_the_definition_compares_an_imported_machine_with_its_declaration(self):
        labels = LABELS.replace("actor Labeler", "permission ReviewLabel\nactor Labeler grants ReviewLabel")
        labels = labels.replace("Label.Review @Labeler", "Label.Review @ReviewLabel")
        self.parse(AUDIT, labels=labels)
        (self.root / "main.pdl").write_text(AUDIT, encoding="utf-8")
        plan = load(sorted(self.root.glob("*.pdl")))
        self.assertEqual(compare(plan.modules), [])
        design = self.root / "d.pdl"
        design.write_text("design d\nscreen S @Labeler {\nshows Label\n}\n", encoding="utf-8")
        plan = load(sorted(self.root.glob("*.pdl")))
        untriggered = [(f.kind, f.path.name, f.line) for f in compare(plan.modules, plan.designs)]
        self.assertEqual(untriggered, [("UNTRIGGERED", "labels.pdl", 7)])
        design.write_text("design d\nscreen S @Labeler {\ntriggers Label.Review\n}\n", encoding="utf-8")
        plan = load(sorted(self.root.glob("*.pdl")))
        self.assertEqual(compare(plan.modules, plan.designs), [])
        parsed = plan.designs[0][1]
        self.assertEqual(check_design(parsed, beside(design)), [])
        self.assertIn("| 라벨의 'Review' | labels |", render_design(parsed, beside(design), []))


SHARED_ORDER = 'module common\nactor Clerk\nOrder key (id) passive { id: Text }\ntext { Order "주문" Order.id "식별자" }\n'


class EntitySliceTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, **files: str) -> Module:
        for name, content in files.items():
            (self.root / f"{name}.pdl").write_text(content, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def test_an_importing_module_adds_fields_to_an_imported_entity(self):
        text = (
            'module m\nimport "common.pdl"\nGrade : {Gold, Plain}\n'
            "Order key (id) passive {\nid: Text\ngrade: Grade fixed\n}\nscope Order 1\n"
            'Flow of Order : {Open, Shipped} init Open final {Shipped}\n'
            "Flow.Ship @Clerk {\nFlow = Open & this.grade = Gold => Flow' = Shipped\nelse reject\n}\n"
            "Flow.Force @Clerk {\nFlow = Open => Flow' = Shipped\nelse reject\n}\n"
            'text { Order.grade "등급" }\n'
        )
        module = self.parse(text, common=SHARED_ORDER)
        self.assertEqual([f for f in check(module) if f.blocking], [])
        [order] = module.entities
        self.assertEqual((order.fields, order.fixed, order.label), ([("id", "Text"), ("grade", "Grade")], ["grade"], "주문"))
        self.assertEqual(order.field_labels, {"id": "식별자", "grade": "등급"})
        self.assertFalse(module.imported(order.line), "the slice of the importing module names the joined entity")

    def test_slices_of_two_imported_files_join_in_the_importing_module(self):
        noted = SHARED_ORDER.replace("module common", "module noted").replace("id: Text }", "id: Text\nnote: Text }")
        dated = SHARED_ORDER.replace("module common\nactor Clerk", "module dated").replace("id: Text }", "id: Text\nday: Day }")
        module = self.parse('module m\nimport "noted.pdl"\nimport "dated.pdl"\n', noted=noted, dated=dated)
        self.assertEqual([f for f in check(module) if f.blocking], [])
        self.assertEqual([entity.fields for entity in module.entities], [[("id", "Text"), ("note", "Text"), ("day", "Day")]])
        self.assertEqual(module.entities[0].line, parse_module(noted, self.root / "noted.pdl").entities[0].line + 1_000_000)

    def test_slices_that_disagree_stay_apart_as_a_duplicate_of_the_importing_module(self):
        text = 'module m\nimport "common.pdl"\n\nOrder key (code) passive {\ncode: Text\nid: Day\n}\n'
        [finding] = [f for f in check(self.parse(text, common=SHARED_ORDER)) if f.blocking]
        self.assertEqual((finding.kind, finding.path, finding.line), ("DUPLICATE", None, 4))
        reason = "cannot be joined: key code against id; field id is Day against Text"
        self.assertEqual(finding.message, f"Order is defined twice (line 4 and line 3 of common.pdl), and the slices of the entity {reason}")
        fixed = 'module m\nimport "common.pdl"\nOrder key (id) passive { id: Text fixed }\n'
        [finding] = [f for f in check(self.parse(fixed)) if f.blocking]
        self.assertIn("field id is fixed against neither fixed nor var", finding.message)
        added = 'module m\nimport "common.pdl"\nOrder key (id) passive { id: Text\nday: Day }\nOrder { id: Text\nnote: Text }\n'
        self.assertEqual([(f.kind, f.line) for f in check(self.parse(added)) if f.blocking], [("DUPLICATE", 5)])

    def test_one_file_that_declares_an_entity_twice_holds_a_duplicate(self):
        text = 'module m\nimport "common.pdl"\nOrder { day: Day }\nOrder { note: Text }\n'
        findings = [(f.kind, f.line) for f in check(self.parse(text, common=SHARED_ORDER)) if f.blocking]
        self.assertEqual(findings, [("DUPLICATE", 4)])

    def test_an_imported_file_labels_a_field_of_a_file_that_the_importing_module_imports_first(self):
        middle = 'module middle\nimport "common.pdl"\ntext { Order.id "주문 번호" }\n'
        module = self.parse('module m\nimport "common.pdl"\nimport "middle.pdl"\n', common=SHARED_ORDER, middle=middle)
        self.assertEqual(module.entities[0].field_labels, {"id": "주문 번호"})
        self.assertEqual([f for f in check(module) if f.blocking], [])

    def test_a_slice_that_arrives_through_an_import_of_an_import_joins_the_entity_imported_directly(self):
        graded = 'module graded\nimport "common.pdl"\nGrade : {Gold, Plain}\nOrder key (id) passive { id: Text\ngrade: Grade }\n'
        middle = 'module middle\nimport "common.pdl"\nimport "graded.pdl"\n'
        text = (
            "Line key (id) passive {\nid: Text\norder: Order fixed\n}\nscope Line 1\nscope Order 1\n"
            "derive LineGrade of Line : Grade from Order.grade\n"
            'Flow of Line : {Open, Done} init Open final {Done}\n'
            "Flow.Finish @Clerk {\nFlow = Open & this.order.grade = Gold => Flow' = Done\nelse reject\n}\n"
        )
        files = {"common": SHARED_ORDER, "graded": graded, "middle": middle}
        for imports in ('import "common.pdl"\nimport "middle.pdl"\n', 'import "middle.pdl"\nimport "common.pdl"\n'):
            module = self.parse(f"module m\n{imports}{text}", **files)
            self.assertEqual([f for f in check(module) if f.blocking], [])
            [order] = [entity for entity in module.entities if entity.name == "Order"]
            self.assertEqual(order.fields, [("id", "Text"), ("grade", "Grade")])

    def test_the_duplicate_of_an_imported_slice_is_reported_in_the_importing_module(self):
        text = 'module m\nimport "common.pdl"\nOrder key (id) passive { id: Day }\n'
        [finding] = [f for f in check(self.parse(text, common=SHARED_ORDER)) if f.blocking]
        self.assertEqual((finding.path, finding.line), (None, 3))
        self.assertIn("(line 3 and line 3 of common.pdl)", finding.message)


REPORTS = (
    "module reports\nReport key (id) passive {\nid: Text\nday: Day\n}\nscope Report 1\n"
    "derive LatestReport of Report : Report? from Report.day\n"
    'text { LatestReport "최근 보고" }\n'
)
NOTICES = (
    "module notices\nactor Staff\nNotice key (id) { id: Text }\nscope Notice 1\nShown : {Visible, Hidden}\n"
    "action ViewNotice by (Staff) on (Notice)\n"
    "permit Staff ViewNotice Notice: Shown = Visible\nforbid Staff ViewNotice Notice: Shown = Hidden\n"
)
BOARD = (
    'module board\nimport "notices.pdl"\n'
    "Board : {Open, Closed} init Open cyclic\n"
    "Board.Close @Staff {\nBoard = Open => Board' = Closed\nelse reject\n}\n"
    "Board.Reopen @Staff {\nBoard = Closed => Board' = Open\nelse reject\n}\n"
)
DESK_NOTICES = (
    "module notices\nactor Staff\nNotice key (id) { id: Text }\nscope Notice 1\n"
    "Desk : {Shut, Staffed} init Shut cyclic\n"
    "Desk.Open @Staff {\nDesk = Shut => Desk' = Staffed\nelse reject\n}\n"
    "Desk.Close @Staff {\nDesk = Staffed => Desk' = Shut\nelse reject\n}\n"
    "action ViewNotice by (Staff)\n"
    "permit Staff ViewNotice *: Desk = Staffed\nforbid Staff ViewNotice *: Desk = Shut\n"
)
POST = 'module posts\nimport "notices.pdl"\nPost key (id) { id: Text }\nscope Post 1\n'


class ImportedViewAndRuleTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, **files: str) -> Module:
        for name, content in files.items():
            (self.root / f"{name}.pdl").write_text(content, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def test_a_computed_value_reads_an_imported_computed_value(self):
        text = 'module shown\nimport "reports.pdl"\nderive ShownReport of Report : Report? from LatestReport\n'
        module = self.parse(text, reports=REPORTS)
        self.assertEqual(check(module), [])
        document = render(module, [])
        self.assertIn("최근 보고", document)
        self.assertNotIn("- 최근 보고", document)
        self.assertEqual(Names(module, "ko").show("LatestReport"), "최근 보고")
        again = self.parse(text + "derive LatestReport of Report : Text from Report.day\n")
        self.assertEqual([f.kind for f in check(again)], ["DUPLICATE"])

    def test_the_holes_of_an_imported_computed_value_stay_with_its_file(self):
        broken = REPORTS.replace("from Report.day", "from Report.missing")
        module = self.parse('module shown\nimport "reports.pdl"\n', reports=broken)
        self.assertEqual(check(module), [])
        self.assertEqual([f.kind for f in check(parse_module(broken))], ["UNDEFINED"])

    def test_a_computed_value_reads_an_enum_variable_without_a_link(self):
        text = REPORTS + "Mode : {Live, Paused}\nderive Shown of Report : Text from Mode\n"
        self.assertEqual(check(parse_module(text)), [])

    def test_imported_rules_cover_the_combinations_of_their_file(self):
        self.assertEqual(check(self.parse(BOARD, notices=NOTICES)), [])
        self.assertNotIn("권한 규칙", render(self.parse(BOARD), []))

    def test_the_holes_of_imported_rules_stay_with_their_file(self):
        gap = NOTICES.replace("forbid Staff ViewNotice Notice: Shown = Hidden\n", "permit Staff ViewNotice Missing\n")
        self.assertEqual(check(self.parse(BOARD, notices=gap)), [])
        self.assertEqual(sorted(f.kind for f in check(parse_module(gap))), ["INAPPLICABLE", "UNCOVERED", "UNDEFINED"])

    def test_an_importing_module_that_adds_a_rule_checks_every_rule_of_the_combination(self):
        text = BOARD + "forbid Staff ViewNotice Notice: Shown = Visible\n"
        findings = check(self.parse(text, notices=NOTICES))
        self.assertEqual([(f.kind, f.path, f.subject) for f in findings], [("CONTRADICTION", None, ("Staff", "ViewNotice", "Notice"))])

    def test_an_imported_rule_covers_an_entity_of_the_importing_module(self):
        narrow = NOTICES.replace("action ViewNotice by (Staff) on (Notice)", "action ViewNotice by (Staff)")
        findings = check(self.parse(POST, notices=narrow))
        self.assertEqual([(f.kind, f.subject) for f in findings], [("UNCOVERED", ("Staff", "ViewNotice", "Post"))])
        wide = narrow.replace("ViewNotice Notice: Shown", "ViewNotice *: Shown")
        self.assertEqual(check(self.parse(POST, notices=wide)), [])

    def test_imported_rules_bring_the_machines_they_read_only_for_a_combination_the_module_checks(self):
        module = self.parse(BOARD, notices=DESK_NOTICES)
        self.assertEqual(check(module), [])
        self.assertEqual([machine.name for machine in without_unread_imports(module).machines], ["Board"])
        posts = self.parse(POST)
        self.assertEqual(check(posts), [])
        self.assertEqual([machine.name for machine in without_unread_imports(posts).machines], ["Desk"])


POSES = """
module poses
permission PoseLabel, PoseReview, ReopenTask
actor Labeler grants PoseLabel
actor Lead grants PoseReview, ReopenTask
Vertex : {Valid, Invalid}
Flag : {No, Yes}
Task key (id) passive { id: Text, picked: Flag }
scope Task 2
Flow of Task : {Waiting, Running, Done} init Waiting cyclic
Lock of Task : {Free, Held} init Free cyclic
Flow.Start @Labeler {
    Flow = Waiting => Flow' = Running & this.Lock' = Held
    else reject
}
Flow.Finish @Labeler {
    Flow = Running => Flow' = Done & this.Lock' = Free
    else reject
}
event BorderSnap @PoseLabel, PoseReview {
    Vertex = Invalid => reject as bad_vertex
    else accept
}
event ReopenFiltered @ReopenTask {
    (all t in Task: t.picked = Yes => t.Flow in {Waiting, Done})
        => all t in Task: t.picked = Yes => t.Flow' = Waiting
    else reject
}
inv held_while_running: all t in Task: t.Lock = Held => t.Flow = Running
"""
POSES_TEXT = """text {
    module "자세 라벨"
    PoseLabel "자세 라벨"
    PoseReview "자세 검수"
    ReopenTask "작업 재개"
    Vertex "꼭짓점"
    Vertex.Invalid "유효하지 않음"
    Task "작업"
    Flow "흐름"
    Flow.Waiting "대기"
    BorderSnap "꼭짓점 맞춤" why "경계를 가장 가까운 꼭짓점에 맞춘다."
    BorderSnap.bad_vertex why "꼭짓점이 잘못되면 맞추지 않는다."
    ReopenFiltered "선택 작업 재개" why "고른 작업을 한꺼번에 대기로 되돌린다."
}
"""
POSES_GUARD = "    (all t in Task: t.picked = Yes => t.Flow in {Waiting, Done})\n        => all"
GATE = """
module gate
actor Keeper
Gate : {Closed, Open} init Closed cyclic
Gate.Close @Keeper {
    Gate = Open => Gate' = Closed
    else reject
}
event OpenGate @Keeper {
    Gate = Closed => Gate' = Open
    else reject
}
event Knock @Keeper {
    Gate = Open => ignore
    else accept
}
"""
OPEN_GATE = "    Gate = Closed => Gate' = Open\n    else reject\n"
EXPIRE = "event Expire @time {\n    Gate = Open => Gate' = Closed as expire\n    else ignore\n}\n"


class RequestTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in unraced(check(parse_module(text)))]

    def error(self, text: str) -> str:
        with self.assertRaises(PdlSyntaxError) as raised:
            parse_module(text)
        return raised.exception.message

    def test_the_two_examples_build_clean(self):
        self.assertEqual(self.findings(POSES), [])
        self.assertEqual(self.findings(POSES + POSES_TEXT), [])
        self.assertEqual(self.findings(GATE), [])
        module = parse_module(POSES)
        self.assertEqual([request.name for request in module.requests], ["BorderSnap", "ReopenFiltered"])
        self.assertEqual([machine.name for machine in module.machines], ["Flow", "Lock"])

    def test_the_clauses_cover_every_case_and_agree(self):
        uncovered = GATE.replace(OPEN_GATE, "    Gate = Closed => Gate' = Open\n")
        self.assertEqual(self.findings(uncovered), [("UNCOVERED", "OpenGate has no outcome when Gate=Open (1 combinations)")])
        self.assertEqual([f.subject for f in check(parse_module(uncovered))], [("OpenGate",)])
        clash = GATE.replace(OPEN_GATE, "    Gate = Closed => Gate' = Open\n    Gate in {Closed, Open} => reject\n")
        self.assertEqual(self.findings(clash), [("CONTRADICTION", "OpenGate has conflicting outcomes when Gate=Closed (1 combinations)")])
        refusing = GATE.replace("    Gate = Open => ignore\n    else accept\n", "    Gate = Open => ignore\n")
        self.assertEqual(self.findings(refusing), [("UNCOVERED", "Knock has no outcome when Gate=Closed (1 combinations)")])
        empty = GATE + "event Nothing @Keeper {\n}\n"
        self.assertEqual(self.findings(empty), [("UNCOVERED", "Nothing has no outcome when any condition")])

    def test_an_accepting_clause_names_a_defined_actor(self):
        self.assertEqual(self.findings(GATE.replace("event Knock @Keeper {", "event Knock {")), [("OWNERLESS", "Knock has no actor")])
        self.assertEqual([f.line for f in check(parse_module(GATE.replace("event Knock @Keeper {", "event Knock {")))], [15])
        self.assertEqual(self.findings(GATE.replace("event OpenGate @Keeper {", "event OpenGate {")), [("OWNERLESS", "OpenGate has no actor")])
        clause = GATE.replace("event OpenGate @Keeper {", "event OpenGate {").replace("Gate' = Open\n", "Gate' = Open @Keeper\n")
        self.assertEqual(self.findings(clause), [])
        undefined = self.findings(GATE.replace("event Knock @Keeper {", "event Knock @Ghost {"))
        self.assertEqual(undefined, [("UNDEFINED", "Ghost in Knock is neither an actor nor a permission")])
        for clause in ("Gate = Open => ignore @Keeper", "else reject @Keeper"):
            with self.subTest(clause=clause):
                self.assertIn("changes nothing, so it names no actor", self.error(GATE.replace("Gate = Open => ignore", clause)))
        ownerless = POSES.replace("event ReopenFiltered @ReopenTask {", "event ReopenFiltered {")
        self.assertEqual(self.findings(ownerless), [("OWNERLESS", "ReopenFiltered has no actor")])

    def test_time_causes_an_event_with_a_time_limit(self):
        self.assertEqual(self.findings(GATE + EXPIRE), [("MISSING", f"Expire {UNLIMITED}")])
        limited = GATE + EXPIRE + 'text { Expire.expire after "열린 지 10분" }\n'
        self.assertEqual(self.findings(limited), [])
        self.assertEqual(parse_module(limited).requests[2].transitions[0].after, "열린 지 10분")

    def test_an_event_without_a_machine_names_no_this_and_no_counter(self):
        instance = "event BorderSnap belongs to no machine, so its clauses have no instance to name as this"
        for clause in (
            "this.picked = Yes => reject",
            "Vertex = Invalid => all t in Task: t != this => t.Flow' = Done",
            "Vertex = Invalid => this.Flow' = Done",
        ):
            with self.subTest(clause=clause):
                self.assertEqual(self.error(POSES.replace("Vertex = Invalid => reject", clause)), instance)
        counter = "event Count belongs to no machine, so its clauses set no counter"
        for change in ("Tries' = 1", "Tries' = Tries + 1"):
            with self.subTest(change=change):
                text = GATE + "Gate.Tries : 0..2\nevent Count @Keeper {\n    Gate = Open => %s\n    else reject\n}\n" % change
                self.assertEqual(self.error(text), counter)

    def test_the_name_is_a_definition_of_the_module(self):
        self.assertEqual(self.findings(GATE + "event Gate @Keeper {\n    else accept\n}\n"), [("DUPLICATE", "Gate is defined twice (line 4 and line 17)")])
        self.assertEqual(self.findings(GATE + "event Knock @Keeper {\n    else accept\n}\n"), [("DUPLICATE", "Knock is defined twice (line 13 and line 17)")])
        reserved = "time is the reserved actor for the passing of time, so nothing else takes the name"
        self.assertEqual(self.error(GATE + "event time @Keeper {\n    else accept\n}\n"), reserved)

    def test_a_guard_that_starts_with_a_quantifier_takes_parentheses(self):
        bare = POSES.replace(POSES_GUARD, "    all t in Task: t.picked = Yes => t.Flow in {Waiting, Done}\n        => all")
        message = "a quantifier extends as far to the right as it can, so a guard that starts with one takes parentheses"
        self.assertEqual(self.error(bare), message)
        machine = "Flow = Waiting => Flow' = Running & this.Lock' = Held"
        self.assertEqual(self.error(POSES.replace(machine, "some t in Task: t.picked = Yes => Flow' = Running")), message)

    def test_a_change_follows_the_rules_of_a_change_of_a_machine_clause(self):
        twice = GATE.replace("Gate = Closed => Gate' = Open", "Gate = Closed => Gate' = Open & Gate' = Closed")
        clash = [(f.kind, f.message, f.subject) for f in check(parse_module(twice)) if f.kind == "CONTRADICTION"]
        self.assertEqual(clash, [("CONTRADICTION", "the changes of the clause set Gate to Open and Closed in one step", ("OpenGate", "Gate"))])
        ghost = GATE.replace("Gate = Closed => Gate' = Open", "Gate = Closed => Gate' = Open & Ghost' = On")
        self.assertEqual(self.findings(ghost), [("UNDEFINED", "Ghost is not a machine, so a clause cannot set it")])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            base = GATE.replace("module gate", "module base").split("event OpenGate")[0]
            (root / "base.pdl").write_text(base, encoding="utf-8")
            main = 'module main\nimport "base.pdl"\nevent OpenGate @Keeper {\n' + OPEN_GATE + "}\n"
            refused = "Gate is refused, because machine Gate is imported and a module changes only the machines it declares"
            self.assertEqual([(f.kind, f.message) for f in check(parse_module(main, root / "main.pdl"))], [("UNDEFINED", refused)])
            reading = main.replace("Gate' = Open", "accept")
            self.assertEqual(check(parse_module(reading, root / "main.pdl")), [])
            self.assertIn("Gate", [machine.name for machine in without_unread_imports(parse_module(reading, root / "main.pdl")).machines])

    def test_the_bulk_change_keeps_the_invariant_because_it_changes_all_or_nothing(self):
        request = expand(parse_module(POSES))[0].requests[1]
        self.assertEqual([t.variant for t in request.transitions], [0, 1, 2, 3])
        self.assertEqual([t.updates for t in request.transitions][0], [("Task1.Flow", "Waiting"), ("Task2.Flow", "Waiting")])
        unguarded = POSES.replace(POSES_GUARD, "    => all")
        findings = unraced(check(parse_module(unguarded)))
        self.assertEqual([f.kind for f in findings], ["INVARIANT_VIOLATED"])
        self.assertEqual(findings[0].witness.path if findings[0].witness else [], ["Task1.Flow: Start", "ReopenFiltered"])
        self.assertIn("fails after: Task1.Flow: Start -> ReopenFiltered (", findings[0].message)
        for text in (POSES, unguarded):
            listed = [(f.kind, f.line) for f in check(parse_module(text)) if f.kind in ("INVARIANT_VIOLATED", "UNREACHABLE")]
            with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
                solved = [(f.kind, f.line) for f in check(parse_module(text)) if f.kind in ("INVARIANT_VIOLATED", "UNREACHABLE")]
            self.assertEqual(solved, listed, text[-80:])

    def test_a_state_that_only_an_event_without_a_machine_enters_or_leaves_is_reachable(self):
        module = expand(parse_module(GATE))[0]
        self.assertEqual(entering(module.machines, module.requests), {"Gate": {("Closed", "Open")}})
        self.assertEqual(entering(module.machines), {})
        still = GATE.replace("Gate = Closed => Gate' = Open", "Gate = Closed => accept")
        self.assertEqual(self.findings(still), [("UNREACHABLE", "state Open of Gate cannot be reached")])
        self.assertNotIn("TRAP", [kind for kind, _ in self.findings(POSES)])
        trapped = POSES.replace(POSES_GUARD + " t in Task: t.picked = Yes => t.Flow' = Waiting", "    => accept")
        self.assertIn(("TRAP", "state Done of Task1.Flow cannot return to the initial state"), self.findings(trapped))
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            self.assertEqual([kind for kind, _ in self.findings(GATE)], ["TOO_LARGE"])

    def test_accept_keeps_a_machine_in_its_state(self):
        stays = GATE.replace("    Gate = Open => Gate' = Closed\n    else reject\n", "    Gate = Open => Gate' = Closed\n    Gate = Closed => accept\n")
        run = "run stays: Gate = Closed -> Close -> Gate = Closed\n"
        self.assertEqual(self.findings(stays + run), [])
        transition = parse_module(stays).machines[0].transitions[1]
        self.assertEqual((transition.source, transition.target, transition.stays, transition.updates), ("Closed", "Closed", True, []))
        otherwise = GATE.replace("Gate' = Closed\n    else reject", "Gate' = Closed\n    else accept")
        self.assertEqual(self.findings(otherwise + run), [])
        self.assertEqual([(h.kind, h.actors) for h in parse_module(otherwise).machines[0].handlings], [("accept", ["Keeper"])])
        ownerless = otherwise.replace("Gate.Close @Keeper {", "Gate.Close {").replace("Gate' = Closed\n", "Gate' = Closed @Keeper\n")
        self.assertEqual(self.findings(ownerless), [("OWNERLESS", "else accept on Close has no actor")])
        for text, written in ((stays, "    Gate = Closed => accept\n"), (otherwise, "    else accept\n"), (ownerless, "    else accept\n")):
            with self.subTest(written=written):
                printed = to_text(parse_module(text))
                self.assertIn(written, printed)
                self.assertEqual(to_text(parse_module(printed)), printed)
        self.assertIn("Gate.Close {\n    Gate = Open => Gate' = Closed @Keeper\n    else accept\n}", to_text(parse_module(ownerless)))
        module = parse_module(otherwise)
        self.assertIn("- 위에 적은 경우가 아니면 다음 사건은 받아들인다: 'Close' (주체: Keeper)", render(module, check(module)))
        self.assertIn("- Except for the cases above, these events are accepted: 'Close' (actor: Keeper)", render(module, check(module), "en"))
        self.assertIn("expected reject or ignore but found 'accept'", self.error(GATE.replace("init Closed cyclic", "init Closed cyclic else accept")))

    def test_a_run_replays_an_event_without_a_machine(self):
        for run, expected in (
            ("run mixed: Gate = Closed -> OpenGate, Knock, Gate.Close, Knock -> Gate = Closed", []),
            ("run bare: Gate = Closed -> Knock, OpenGate, Knock -> Gate = Open", []),
            ("run refused: Gate = Open -> OpenGate -> Gate = Open", [("SCENARIO_FAILED", "scenario refused: OpenGate is not accepted (Gate=Open)")]),
            ("run moved: Gate = Closed -> OpenGate -> Gate = Closed", [("SCENARIO_FAILED", "scenario moved ends with Gate is Open instead of Closed")]),
            ("run single: Gate = Closed -> OpenGate, Close -> Gate = Closed", [("UNDEFINED", "scenario single: OpenGate is not an event of Gate")]),
        ):
            with self.subTest(run=run):
                self.assertEqual(self.findings(GATE + run + "\n"), expected)
        scenario = parse_module(GATE + "run bare: Gate = Closed -> Knock, OpenGate -> Gate = Open\n").joint_scenarios[0]
        self.assertEqual(scenario.events, [("", "Knock"), ("", "OpenGate")])
        message = "run wrong writes Close without a machine, which only an event without a machine allows"
        self.assertEqual(self.error(GATE + "run wrong: Gate = Open -> Gate.Close, Close -> Gate = Closed\n"), message)
        printed = to_text(parse_module(GATE + "run r: Gate = Closed -> OpenGate, Knock -> Gate = Open\n"))
        self.assertIn("run r: Gate = Closed -> OpenGate, Knock -> Gate = Open\n", printed)
        self.assertEqual(parse_module(printed).joint_scenarios[0].events, [("", "OpenGate"), ("", "Knock")])
        module = parse_module(GATE + "run r: Gate = Closed -> OpenGate, Gate.Close -> Gate = Closed\n")
        self.assertIn("- 사건 순서: OpenGate, Gate: Close", render(module, check(module)))

    def test_a_guarded_refusal_wins_over_the_else_clause_in_a_run(self):
        flagged = "module m\nactor X\nS : {On, Off}\nM : {A, B} init A final {B}\nM.Go @X {\nM = A & S = On => M' = B\nM = A & S = Off => reject\nelse ignore\n}\n"
        self.assertEqual(self.findings(flagged + "run r: M = A & S = On -> Go -> M = B\n"), [])
        self.assertEqual(self.findings(flagged + "run r: M = B -> Go -> M = B\n"), [])
        failed = self.findings(flagged + "run r: M = A & S = Off -> Go -> M = A\n")
        self.assertEqual(failed, [("SCENARIO_FAILED", "scenario r: Go is not accepted in A")])

    def test_the_text_block_labels_an_event_without_a_machine_and_its_clauses(self):
        module = parse_module(POSES + POSES_TEXT)
        snap = module.requests[0]
        self.assertEqual((snap.label, snap.why), ("꼭짓점 맞춤", "경계를 가장 가까운 꼭짓점에 맞춘다."))
        self.assertEqual([(h.kind, h.why) for h in snap.handlings], [("reject", "꼭짓점이 잘못되면 맞추지 않는다."), ("accept", "")])
        otherwise = parse_module(POSES + POSES_TEXT.replace("text {\n", 'text {\n    BorderSnap.else why "맞출 수 있다."\n'))
        self.assertEqual([h.why for h in otherwise.requests[0].handlings], ["꼭짓점이 잘못되면 맞추지 않는다.", "맞출 수 있다."])
        for entry, message in (
            ('BorderSnap stored "x"', "which it does not take"),
            ('BorderSnap mixed "x"', "which it does not take"),
            ('BorderSnap.bad_vertex after "x"', "which it does not take"),
            ('BorderSnap.bad_vertex "라벨"', "which it does not take"),
            ('BorderSnap.Ghost why "x"', "text names BorderSnap.Ghost, which is not defined"),
            ('BorderSnap.else.x why "x"', "text names BorderSnap.else.x, which is not defined"),
        ):
            with self.subTest(entry=entry):
                self.assertIn(message, self.error(POSES + POSES_TEXT.replace("text {\n", "text {\n    %s\n" % entry)))
        self.assertIn("text names OpenGate.else", self.error(GATE.replace(OPEN_GATE, "    Gate = Closed => Gate' = Open\n") + 'text { OpenGate.else why "x" }\n'))

    def test_the_document_lists_the_events_without_a_machine(self):
        module = parse_module(POSES + POSES_TEXT)
        korean = render(module, check(module))
        self.assertIn(
            "## 요청\n\n### 꼭짓점 맞춤\n\n경계를 가장 가까운 꼭짓점에 맞춘다.\n\n"
            "- 꼭짓점이 '유효하지 않음'일 때 받아들이지 않는다.\n  - 근거: 꼭짓점이 잘못되면 맞추지 않는다.\n"
            "- 그 밖에는 받아들인다. (주체: 자세 라벨 권한을 가진 계정, 자세 검수 권한을 가진 계정)\n\n"
            "### 선택 작업 재개\n\n고른 작업을 한꺼번에 대기로 되돌린다.\n\n"
            "- `∀ t ∈ 작업 : t의 picked = 'Yes' ⇒ t의 흐름 ∈ {'대기', 'Done'}` 조건이 성립할 때 다음을 변경한다: "
            "작업 t마다 t의 picked가 'Yes'일 때 흐름 = 대기. (주체: 작업 재개 권한을 가진 계정)\n"
            "- 그 밖에는 받아들이지 않는다.\n",
            korean,
        )
        self.assertIn("- 다른 사건이 변경: '선택 작업 재개' -> 대기\n", korean)
        # The permission section shows the label of a permission without its identifier.
        self.assertIn("- 자세 라벨\n  - 필요한 곳: '꼭짓점 맞춤'\n", korean)
        self.assertNotIn("(PoseLabel)", korean)
        self.assertIn("- 작업 재개\n  - 필요한 곳: '선택 작업 재개'\n", korean)
        english = render(module, check(module), "en")
        self.assertIn(
            "## Requests\n\n### BorderSnap\n\n경계를 가장 가까운 꼭짓점에 맞춘다.\n\n"
            "- When Vertex is Invalid, BorderSnap is rejected.\n  - Rationale: 꼭짓점이 잘못되면 맞추지 않는다.\n"
            "- Otherwise, BorderSnap is accepted. (actor: anyone holding PoseLabel, anyone holding PoseReview)\n",
            english,
        )
        self.assertIn(
            "- When `∀ t ∈ Task : t.picked = Yes ⇒ t.Flow ∈ {Waiting, Done}` holds, ReopenFiltered changes "
            "every Task t where t.picked is Yes: Flow = Waiting. (actor: anyone holding ReopenTask)\n"
            "- Otherwise, ReopenFiltered is rejected.\n",
            english,
        )
        self.assertIn("- Changed by other events: ReopenFiltered -> Waiting\n", english)
        self.assertIn("- PoseLabel\n  - Required by: BorderSnap\n", english)
        timed = parse_module(GATE + EXPIRE + 'text { Expire.expire after "열린 지 10분" why "오래 열어 두지 않는다." }\n')
        self.assertIn(
            "- Gate가 'Open'일 때 다음을 변경한다: Gate = Closed. (주체: 시간 경과) (제한 시간: 열린 지 10분)\n  - 근거: 오래 열어 두지 않는다.\n",
            render(timed, check(timed)),
        )
        self.assertNotIn("## 요청", render(parse_module(DOOR), []))

    def test_a_design_file_triggers_an_event_without_a_machine(self):
        design = 'design board\nscreen Snap @PoseLabel {\ntriggers BorderSnap, Flow.Start\n}\ntext { Snap.BorderSnap note "단추로 맞춘다." }\n'
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "poses.pdl").write_text(POSES + POSES_TEXT, encoding="utf-8")
            (root / "board.pdl").write_text(design, encoding="utf-8")
            parsed, findings = compile_text(design, root / "board.pdl")
            self.assertEqual(findings, [])
            assert isinstance(parsed, Design)
            self.assertIn("| 꼭짓점 맞춤 | 자세 라벨 | 단추로 맞춘다. |", render_design(parsed, beside(root / "board.pdl"), []))
            self.assertIn("| BorderSnap | poses | 단추로 맞춘다. |", render_design(parsed, beside(root / "board.pdl"), [], "en"))
            printed = 'design board\n\nscreen Snap @PoseLabel {\n    triggers BorderSnap, Flow.Start\n}\n\ntext {\n    Snap.BorderSnap note "단추로 맞춘다."\n}\n'
            self.assertEqual(to_text(parsed), printed)
            ghost = "design board\nscreen S { triggers Ghost }\n"
            _, findings = compile_text(ghost, root / "board.pdl")
            self.assertEqual([(f.kind, f.message) for f in findings], [("UNDEFINED", "Ghost triggered by screen S is not an event without a machine")])
        with self.assertRaises(PdlSyntaxError) as raised:
            syntax.parse("design d\nscreen S { triggers A.B.C }\n")
        self.assertIn("Machine.Event or as the name of an event without a machine, not A.B.C", raised.exception.message)

    def test_the_definition_compares_events_without_a_machine(self):
        poses = [(Path("poses.pdl"), parse_module(POSES))]
        self.assertEqual(compare(poses), [])
        without = parse_module(POSES.replace("event BorderSnap @PoseLabel, PoseReview {\n    Vertex = Invalid => reject as bad_vertex\n    else accept\n}\n", ""))
        self.assertEqual([f.key for f in compare([(Path("poses.pdl"), without)])], ["UNREFERENCED:PoseLabel", "UNREFERENCED:PoseReview"])
        empty, full = (syntax.parse(f"design d\nscreen S @PoseLabel {{ {links} }}\n") for links in ("", "triggers BorderSnap, ReopenFiltered"))
        assert isinstance(empty, Design) and isinstance(full, Design)
        self.assertEqual(
            [(f.kind, f.line, f.key, f.message) for f in compare(poses, [(Path("d.pdl"), empty)])],
            [
                ("UNTRIGGERED", 22, "UNTRIGGERED:BorderSnap", "no screen triggers BorderSnap, which a permission causes"),
                ("UNTRIGGERED", 25, "UNTRIGGERED:ReopenFiltered", "no screen triggers ReopenFiltered, which a permission causes"),
            ],
        )
        self.assertEqual(compare(poses, [(Path("d.pdl"), full)]), [])
        twice = "module %s\nactor X\nevent Snap @X {\n    else accept\n}\n"
        modules = [(Path("a.pdl"), parse_module(twice % "a")), (Path("b.pdl"), parse_module(twice % "b"))]
        self.assertEqual(
            [(f.kind, f.path.name, f.message) for f in compare(modules)],
            [("INCONSISTENT", "b.pdl", "event Snap differs from a.pdl:3: a product definition defines an event once")],
        )
        kinds = [(Path("a.pdl"), parse_module(twice % "a")), (Path("b.pdl"), parse_module("module b\nSnap : {A, B}\n"))]
        self.assertEqual([f.message for f in compare(kinds)], ["Snap is a enum here and a event at a.pdl:3"])
        unknown = 'unknown value u { provisional "1" source "s" verified yes }\n'
        assumed = GATE.replace("Gate = Closed => Gate' = Open", "Gate = Closed => Gate' = Open assuming u") + unknown
        self.assertEqual(self.findings(assumed), [])
        self.assertEqual(compare([(Path("gate.pdl"), parse_module(assumed))]), [])
        self.assertEqual([f.key for f in compare([(Path("gate.pdl"), parse_module(GATE + unknown))])], ["UNREFERENCED:u"])
        undeclared = GATE.replace("Gate = Closed => Gate' = Open", "Gate = Closed => Gate' = Open assuming ghost")
        self.assertEqual(self.findings(undeclared), [("UNDEFINED", "assumption ghost of OpenGate is not declared as unknown")])

    def test_the_module_is_written_back(self):
        printed = to_text(parse_module(POSES + POSES_TEXT))
        for part in (
            "event BorderSnap @PoseLabel, PoseReview {\n    Vertex = Invalid => reject as c1\n    else accept\n}\n",
            "event ReopenFiltered @ReopenTask {\n    (all t in Task: t.picked = Yes => t.Flow in {Waiting, Done})"
            " => all t in Task: t.picked = Yes => t.Flow' = Waiting\n    else reject\n}\n",
            '    BorderSnap "꼭짓점 맞춤" why "경계를 가장 가까운 꼭짓점에 맞춘다."\n    BorderSnap.c1 why "꼭짓점이 잘못되면 맞추지 않는다."\n',
        ):
            self.assertIn(part, printed)
        self.assertEqual(to_text(parse_module(printed)), printed)
        self.assertEqual(unraced(check(parse_module(printed))), [])
        for text in (GATE, GATE + EXPIRE + 'text { Expire.expire after "열린 지 10분" }\n', GATE.replace("event Knock @Keeper {", "event Knock {").replace("else accept", "else accept @Keeper")):
            with self.subTest(text=text[-60:]):
                printed = to_text(parse_module(text))
                self.assertEqual(to_text(parse_module(printed)), printed)
                written, read = check(parse_module(printed)), check(parse_module(text))
                self.assertEqual(unraced(written), unraced(read))
                # Formatting moves the clauses that a race note points at, so the notes agree on their subjects.
                self.assertEqual([f.subject for f in written if f.kind == "RACE"], [f.subject for f in read if f.kind == "RACE"])

    def test_the_example_of_the_reference_builds_clean(self):
        from pdl.reference import reference

        example = reference().split("## Events without a machine", 1)[1].split("```")[1]
        context, invariant = POSES.split("event BorderSnap")[0], POSES.rpartition("}\n")[2]
        self.assertEqual(unraced(check(parse_module(context + example + invariant))), [])

    def test_fair_names_an_event_of_a_machine(self):
        self.assertIn("fair names an event written as Machine.Event, not OpenGate", self.error(GATE + "fair OpenGate\n"))


GATE_BASE = """module base
permission OpenPerm
actor Keeper grants OpenPerm
Gate : {Closed, Open} init Closed cyclic
Gate.Close @Keeper {
    Gate = Open => Gate' = Closed
    else reject
}
event OpenGate @OpenPerm {
    Gate = Closed => Gate' = Open
    else reject
}
"""
ALARM = """module main
import "base.pdl"
actor Guard
Alarm : {Off, On} init Off cyclic
Alarm.Ring @Guard {
    Alarm = Off & Gate = Open => Alarm' = On
    else reject
}
Alarm.Stop @Guard {
    Alarm = On => Alarm' = Off
    else reject
}
"""
SWITCH_BASE = """module base
actor Keeper
Switch : {Off, On} init Off cyclic
Gate : {Closed, Open} init Closed cyclic
Switch.Turn @Keeper {
    Switch = Off => Switch' = On & Gate' = Open
    Switch = On => Switch' = Off & Gate' = Closed
}
"""
NEVER_OPENED = "state On of Alarm is never reached once guards and counters are applied"


class ImportedRequestTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, base: str) -> Module:
        (self.root / "base.pdl").write_text(base, encoding="utf-8")
        (self.root / "main.pdl").write_text(text, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def findings(self, text: str, base: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in unraced(check(self.parse(text, base)))]

    def test_an_imported_event_without_a_machine_opens_the_imported_machine(self):
        self.assertEqual(self.findings(ALARM, GATE_BASE), [])
        shut = GATE_BASE.replace("Gate = Closed => Gate' = Open", "Gate = Closed => accept")
        self.assertEqual(self.findings(ALARM, shut), [("UNREACHABLE", NEVER_OPENED)])
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            self.assertEqual([kind for kind, _ in self.findings(ALARM, GATE_BASE)], ["TOO_LARGE"])
            self.assertIn(("UNREACHABLE", NEVER_OPENED), self.findings(ALARM, shut))

    def test_an_imported_machine_that_changes_an_included_machine_joins_the_checks(self):
        self.assertEqual(self.findings(ALARM, SWITCH_BASE), [])
        kept = without_unread_imports(self.parse(ALARM, SWITCH_BASE))
        self.assertEqual([machine.name for machine in kept.machines], ["Alarm", "Switch", "Gate"])
        still = SWITCH_BASE.replace("Switch' = On & Gate' = Open", "Switch' = On")
        self.assertEqual(self.findings(ALARM, still), [("UNREACHABLE", NEVER_OPENED)])

    def test_imported_events_and_machines_that_change_nothing_the_module_reads_stay_out(self):
        lamp = GATE_BASE + "Lamp : {Dark, Lit} init Dark cyclic\nevent Light @Keeper {\n    Lamp = Dark => Lamp' = Lit\n    Lamp = Lit => Lamp' = Dark\n}\n"
        module = self.parse(ALARM, lamp)
        self.assertEqual([request.name for request in module.requests], ["OpenGate", "Light"])
        kept = without_unread_imports(module)
        self.assertEqual(([request.name for request in kept.requests], [machine.name for machine in kept.machines]), (["OpenGate"], ["Alarm", "Gate"]))
        alone = without_unread_imports(self.parse('module other\nimport "base.pdl"\nactor Clerk\n', lamp))
        self.assertEqual((alone.requests, alone.machines), ([], []))
        self.assertEqual(self.findings('module other\nimport "base.pdl"\nactor Clerk\n', lamp), [])

    def test_the_holes_of_an_imported_event_without_a_machine_stay_with_its_file(self):
        broken = GATE_BASE.replace("event OpenGate @OpenPerm {", "event OpenGate {").replace("Gate' = Open\n    else reject\n", "Gate' = Open\n")
        self.assertEqual([f.kind for f in check(parse_module(broken))], ["OWNERLESS", "UNCOVERED"])
        self.assertEqual(self.findings(ALARM, broken), [])
        module = self.parse(ALARM, GATE_BASE)
        korean = render(module, check(module))
        self.assertNotIn("## 요청", korean)
        self.assertNotIn("OpenGate", korean)

    def test_a_run_of_the_importing_module_replays_an_imported_event(self):
        run = "run r: Gate = Closed & Alarm = Off -> OpenGate, Alarm.Ring -> Gate = Open & Alarm = On\n"
        self.assertEqual(self.findings(ALARM + run, GATE_BASE), [])
        failing = "run r: Gate = Closed & Alarm = Off -> Alarm.Ring -> Gate = Closed & Alarm = On\n"
        self.assertEqual([kind for kind, _ in self.findings(ALARM + failing, GATE_BASE)], ["SCENARIO_FAILED"])
        lamp = GATE_BASE + "Lamp : {Dark, Lit} init Dark cyclic\nevent Light @Keeper {\n    Lamp = Dark => Lamp' = Lit\n    Lamp = Lit => Lamp' = Dark\n}\n"
        self.assertEqual(self.findings(ALARM + "run s: Lamp = Dark -> Light -> Lamp = Lit\n", lamp), [])

    def test_a_name_that_two_files_define_as_an_event_without_a_machine_is_a_duplicate(self):
        twice = ALARM + "event OpenGate @Guard {\n    else accept\n}\n"
        self.assertEqual(self.findings(twice, GATE_BASE), [("DUPLICATE", "OpenGate is defined twice (line 13 and line 9 of base.pdl)")])

    def test_the_definition_compares_an_imported_event_without_a_machine_once(self):
        self.parse(ALARM, GATE_BASE)
        plan = load(sorted(self.root.glob("*.pdl")))
        self.assertEqual(compare(plan.modules), [])
        (self.root / "d.pdl").write_text("design d\nscreen S @OpenPerm {\nshows Alarm\n}\n", encoding="utf-8")
        plan = load(sorted(self.root.glob("*.pdl")))
        found = [(f.kind, f.path.name, f.line, f.key) for f in compare(plan.modules, plan.designs)]
        self.assertEqual(found, [("UNTRIGGERED", "base.pdl", 10, "UNTRIGGERED:OpenGate")])
        (self.root / "d.pdl").write_text("design d\nscreen S @OpenPerm {\ntriggers OpenGate\n}\n", encoding="utf-8")
        plan = load(sorted(self.root.glob("*.pdl")))
        self.assertEqual(compare(plan.modules, plan.designs), [])
        design = plan.designs[0][1]
        self.assertEqual(check_design(design, beside(self.root / "d.pdl")), [])
        self.assertIn("| OpenGate | base |", render_design(design, beside(self.root / "d.pdl"), []))
        (self.root / "other.pdl").write_text("module other\nactor Guard\nevent OpenGate @Guard {\n    else accept\n}\n", encoding="utf-8")
        plan = load(sorted(self.root.glob("*.pdl")))
        conflicts = [(f.kind, f.path.name, f.message) for f in compare(plan.modules) if f.blocking]
        self.assertEqual(conflicts, [("INCONSISTENT", "other.pdl", "event OpenGate differs from base.pdl:9: a product definition defines an event once")])


CAUSES = """module photos
permission EditGroundTruth
actor Worker grants EditGroundTruth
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
Report.Close @EditGroundTruth {
    Report = Open => Report' = Closed
    else reject
}
"""
RECORD = "    Report = Open => this.cause' = c\n    else reject\n"
CAUSES_TEXT = """text {
    module "사진 원인"
    EditGroundTruth "정답 편집"
    Cause "원인"
    Cause.Blur "흐림"
    Cause.Glare "반사"
    Cause.Crop "잘림"
    OcrReportPhoto "사진"
    OcrReportPhoto.cause "원인"
    Report "보고"
    Report.Open "열림"
    Report.Closed "닫힘"
    Report.RecordCause "원인 기록"
    Report.Close "닫기"
}
"""
CAUSE_VARIABLE = "Report.RecordCause.c"
BARE = CAUSES.replace("Report.RecordCause(c in Cause?) @EditGroundTruth {\n" + RECORD + "}\n", "")
UNBOUND = BARE.replace("of OcrReportPhoto :", ":")


def reaching(value: str) -> str:
    return f"prop reaches_{value}: reachable all p in OcrReportPhoto: p.cause = {value}\n"


class ParameterTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in check(parse_module(text))]

    def error(self, text: str) -> str:
        with self.assertRaises(PdlSyntaxError) as raised:
            parse_module(text)
        return raised.exception.message

    def test_the_example_builds_clean_and_the_field_takes_each_value(self):
        self.assertEqual(self.findings(CAUSES), [])
        self.assertEqual(self.findings(CAUSES + CAUSES_TEXT), [])
        for value in ("Blur", "Glare", "Crop", "none"):
            with self.subTest(value=value):
                self.assertEqual(self.findings(CAUSES + reaching(value)), [])
        never = CAUSES + "prop never_glare: always all p in OcrReportPhoto: p.cause != Glare\n"
        failed = check(parse_module(never))
        self.assertEqual([f.kind for f in failed], ["ASSERTION_FAILED"])
        self.assertEqual(failed[0].witness.path if failed[0].witness else [], ["OcrReportPhoto1.Report: RecordCause"])
        literal = CAUSES.replace("this.cause' = c", "this.cause' = Blur")
        self.assertEqual([kind for kind, _ in self.findings(literal + reaching("Glare"))], ["ASSERTION_FAILED"])
        module = parse_module(CAUSES)
        self.assertEqual([(p.name, p.type) for p in module.machines[0].parameters["RecordCause"]], [("c", "Cause?")])

    def test_an_optional_parameter_stores_none(self):
        back = CAUSES + "prop back: always all p in OcrReportPhoto: p.Report = Open & p.cause = Blur => can p.cause = none\n"
        self.assertEqual(self.findings(back), [])
        required = back.replace("(c in Cause?)", "(c in Cause)")
        self.assertEqual([kind for kind, _ in self.findings(required)], ["ASSERTION_FAILED"])

    def test_the_copies_of_a_clause_differ_in_the_value_and_count_as_one_clause(self):
        machine = expand(parse_module(CAUSES))[0].machines[0]
        copies = [t for t in machine.transitions if t.event == "RecordCause"]
        self.assertEqual([t.variant for t in copies], [0, 1, 2, 3])
        self.assertEqual([t.conditions for t in copies], [[Atom(CAUSE_VARIABLE, "=", value)] for value in ("Blur", "Glare", "Crop", "none")])
        self.assertEqual([t.updates for t in copies], [[("OcrReportPhoto1.cause", value)] for value in ("Blur", "Glare", "Crop", "none")])
        self.assertEqual(len({t.line for t in copies}), 1)
        ownerless = CAUSES.replace("Report.RecordCause(c in Cause?) @EditGroundTruth {", "Report.RecordCause(c in Cause?) {")
        self.assertEqual(self.findings(ownerless), [("OWNERLESS", "Open -> Open on RecordCause has no actor")])
        undeclared = CAUSES.replace("this.cause' = c\n", "this.cause' = c assuming ghost\n")
        self.assertEqual(self.findings(undeclared), [("UNDEFINED", "assumption ghost of Open -> Open on RecordCause is not declared as unknown")])

    def test_a_guard_reads_the_parameter_and_drops_the_copies_it_rules_out(self):
        guarded = CAUSES.replace(RECORD, "    c = Blur => reject\n    Report = Open & c != Blur => this.cause' = c\n    else reject\n")
        self.assertEqual(self.findings(guarded), [])
        self.assertEqual(self.findings(guarded + "prop no_blur: always all p in OcrReportPhoto: p.cause != Blur\n"), [])
        machine = expand(parse_module(guarded))[0].machines[0]
        self.assertEqual([t.updates[0][1] for t in machine.transitions if t.event == "RecordCause"], ["Glare", "Crop", "none"])
        refusals = [h for h in machine.handlings if h.event == "RecordCause" and h.kind == "reject" and h.conditions]
        self.assertEqual([(h.state, h.conditions) for h in refusals], [("*", [Atom(CAUSE_VARIABLE, "=", "Blur")])])
        listed = CAUSES.replace(RECORD, "    Report = Open & c in {Blur, Glare} => this.cause' = c\n    else reject\n")
        self.assertEqual(self.findings(listed + reaching("Glare")), [])
        self.assertEqual([kind for kind, _ in self.findings(listed + reaching("Crop"))], ["ASSERTION_FAILED"])
        compared = CAUSES.replace(RECORD, "    Report = Open & this.cause = c => accept\n    Report = Open & this.cause != c => this.cause' = c\n    else reject\n")
        self.assertEqual(self.findings(compared + reaching("Crop")), [])

    def test_coverage_and_conflicts_are_judged_for_each_value(self):
        uncovered = CAUSES.replace(RECORD, "    Report = Open & c != none => this.cause' = c\n    Report = Closed => reject\n")
        found = check(parse_module(uncovered))
        self.assertEqual(
            [(f.kind, f.message) for f in found],
            [("UNCOVERED", f"Open on RecordCause has no outcome when {CAUSE_VARIABLE}=none (1 combinations)")],
        )
        self.assertEqual(found[0].subject, ("OcrReportPhoto1.Report", "Open", "RecordCause"))
        self.assertEqual(found[0].witness.assignment if found[0].witness else {}, {CAUSE_VARIABLE: "none"})
        clash = CAUSES.replace(
            RECORD, "    Report = Open & c in {Blur, Glare} => this.cause' = c\n    Report = Open & c = Glare => this.cause' = Crop\n    else reject\n"
        )
        self.assertEqual(
            self.findings(clash), [("CONTRADICTION", f"Open on RecordCause has conflicting outcomes when {CAUSE_VARIABLE}=Glare (1 combinations)")]
        )
        refused = CAUSES.replace(RECORD, "    Report = Open => this.cause' = c\n    c = Crop => reject\n    else reject\n")
        self.assertEqual(
            self.findings(refused), [("CONTRADICTION", f"Open on RecordCause has conflicting outcomes when {CAUSE_VARIABLE}=Crop (1 combinations)")]
        )
        for text, expected in ((CAUSES, Counter()), (uncovered, Counter({"UNCOVERED": 1})), (clash, Counter({"CONTRADICTION": 1}))):
            with self.subTest(text=text[-120:]):
                with mock.patch("pdl.checks.worlds", side_effect=static_only):
                    solved = Counter(f.kind for f in check(parse_module(text)) if f.kind in ("CONTRADICTION", "UNCOVERED"))
                self.assertEqual(solved, expected)

    def test_the_value_of_a_parameter_fits_the_field(self):
        required = CAUSES.replace("Cause? var init none", "Cause var init Blur")
        self.assertEqual(self.findings(required), [("UNDEFINED", "value none of parameter c is not a value of this.cause")])
        self.assertEqual(self.findings(required.replace("(c in Cause?)", "(c in Cause)")), [])
        narrow = CAUSES.replace("Cause : {Blur, Glare, Crop}", "Cause : {Blur, Glare, Crop}\nSmall : {Blur, Glare}").replace(
            "cause: Cause? var init none", "cause: Small? var init none"
        )
        self.assertEqual(self.findings(narrow), [("UNDEFINED", "value Crop of parameter c is not a value of this.cause")])
        same = narrow.replace("(c in Cause?)", "(c in Twin?)").replace("Small : {Blur, Glare}", "Small : {Blur, Glare}\nTwin : {Blur, Glare}")
        self.assertEqual(self.findings(same), [("UNDEFINED", "parameter c ranges over Twin?, which is not the type of this.cause")])

    def test_a_parameter_ranges_over_an_enum_or_a_scoped_entity(self):
        for kind, message in (
            ("Ghost", "Ghost of parameter c of Report.RecordCause is not an enum or a scoped entity"),
            ("Text", "Text of parameter c of Report.RecordCause is not an enum or a scoped entity"),
            ("Report", "Report of parameter c of Report.RecordCause is not an enum or a scoped entity"),
            ("limit", "limit of parameter c of Report.RecordCause is not an enum or a scoped entity"),
            ("Shelf", "entity Shelf of parameter c of Report.RecordCause has no scope"),
            ("OcrReportPhoto?", "parameter c of Report.RecordCause ranges over the instances of OcrReportPhoto, so it takes no ?"),
        ):
            with self.subTest(kind=kind):
                text = CAUSES.replace("(c in Cause?)", f"(c in {kind})").replace("scope OcrReportPhoto 1", "scope OcrReportPhoto 1\nShelf passive {}\nconst limit : 1..2")
                self.assertIn(("UNDEFINED", message), self.findings(text))

    def test_a_parameter_ranges_over_the_instances_of_an_entity(self):
        chosen = BARE.replace("scope OcrReportPhoto 1", "scope OcrReportPhoto 2") + (
            "event Pick(p in OcrReportPhoto, c in Cause?) @EditGroundTruth {\n"
            "    p.Report = Open => p.cause' = c\n"
            "    else reject\n"
            "}\n"
        )
        self.assertEqual(self.findings(chosen + reaching("Glare")), [])
        request = expand(parse_module(chosen))[0].requests[0]
        self.assertEqual(len(request.transitions), 8)
        self.assertIn([Atom("Pick.p", "=", "OcrReportPhoto2"), Atom("Pick.c", "=", "Crop"), Atom("OcrReportPhoto2.Report", "=", "Open")], [t.conditions for t in request.transitions])
        closing = chosen.replace("p.Report = Open => p.cause' = c", "p.Report = Open => p.Report' = Closed").replace("(p in OcrReportPhoto, c in Cause?)", "(p in OcrReportPhoto)")
        self.assertEqual(self.findings(closing + "prop closes: reachable all p in OcrReportPhoto: p.Report = Closed\n"), [])
        self.assertEqual(self.findings(chosen.replace("p.Report = Open =>", "p.Report = Open & p.cause = Blur =>")), [])

    def test_the_name_of_a_parameter_is_local_and_new(self):
        for parameters, message in (
            ("(c in Cause, c in Cause?)", "parameter c of Report.RecordCause is declared twice"),
            ("(Cause in Cause?)", "parameter Cause of Report.RecordCause repeats the name of a definition"),
            ("(Worker in Cause?)", "parameter Worker of Report.RecordCause repeats the name of a definition"),
            ("(Blur in Cause?)", "parameter Blur of Report.RecordCause repeats a value of an enum or a state of a machine"),
            ("(Open in Cause?)", "parameter Open of Report.RecordCause repeats a value of an enum or a state of a machine"),
            ("(this in Cause?)", "parameter this of Report.RecordCause takes the name that names the instance of a clause"),
        ):
            with self.subTest(parameters=parameters):
                self.assertEqual(self.error(CAUSES.replace("(c in Cause?)", parameters)), message)
        bound = CAUSES.replace(RECORD, "    Report = Open & (all c in OcrReportPhoto: c.cause = none) => this.cause' = c\n    else reject\n")
        self.assertEqual(self.error(bound), "parameter c of Report.RecordCause is bound again by a quantifier of the event")
        every = CAUSES.replace(RECORD, "    Report = Open => all c in OcrReportPhoto: c.cause' = Blur\n    else reject\n")
        self.assertEqual(self.error(every), "parameter c of Report.RecordCause is bound again by a quantifier of the event")
        shared = CAUSES + "Report.Clear(c in Cause) @EditGroundTruth {\n    Report = Open & c = Blur => this.cause' = none\n    else reject\n}\n"
        self.assertEqual(self.findings(shared), [])
        self.assertEqual(self.error(CAUSES.replace("(c in Cause?)", "()")), "expected a name but found ')'")
        again = CAUSES + "Report.RecordCause @EditGroundTruth {\n    Report = Closed => reject\n}\n"
        self.assertEqual(self.error(again), "event Report.RecordCause is declared again with other parameters")

    def test_a_machine_state_is_not_set_from_a_parameter(self):
        own = CAUSES.replace("this.cause' = c", "Report' = c")
        self.assertEqual(self.error(own), "a clause sets Report to a state, not to parameter c")
        self.assertEqual(self.error(CAUSES.replace("this.cause' = c", "this.Report' = c")), "a clause sets Report to a state, not to parameter c")
        other = CAUSES + "Desk : {Free, Busy} init Free cyclic\n"
        other = other.replace("this.cause' = c", "Desk' = c")
        self.assertIn(("UNDEFINED", "a clause sets Desk to a state, not to parameter c"), self.findings(other))

    def test_a_change_for_every_instance_stores_the_parameter(self):
        text = BARE.replace("scope OcrReportPhoto 1", "scope OcrReportPhoto 2") + (
            "event MarkAll(c in Cause) @EditGroundTruth {\n"
            "    => all p in OcrReportPhoto: p.Report = Open => p.cause' = c\n"
            "}\n"
        )
        self.assertEqual(self.findings(text + reaching("Crop")), [])
        same = "prop same: always all a in OcrReportPhoto: all b in OcrReportPhoto: a.Report = Open & b.Report = Open & a.cause != none => a.cause = b.cause\n"
        self.assertEqual(self.findings(text + same), [])
        request = expand(parse_module(text))[0].requests[0]
        self.assertEqual(len(request.transitions), 12)
        self.assertEqual({t.line for t in request.transitions}, {request.transitions[0].line})
        ownerless = text.replace("event MarkAll(c in Cause) @EditGroundTruth {", "event MarkAll(c in Cause) {")
        self.assertEqual(self.findings(ownerless), [("OWNERLESS", "MarkAll has no actor")])
        module = parse_module(ownerless)
        self.assertEqual(render(module, check(module)).count("다음을 변경한다"), 1)

    def test_an_event_without_a_machine_takes_parameters(self):
        mark = "event Mark(c in Cause?) @EditGroundTruth {\n    c = Blur => reject\n    c != Blur => OcrReportPhoto1.cause' = c\n}\n"
        text = BARE + mark
        self.assertEqual(self.findings(text + reaching("Glare")), [])
        self.assertEqual([kind for kind, _ in self.findings(text + reaching("Blur"))], ["ASSERTION_FAILED"])
        open_case = text.replace("    c = Blur => reject\n", "")
        self.assertEqual(self.findings(open_case), [("UNCOVERED", "Mark has no outcome when Mark.c=Blur (1 combinations)")])
        self.assertEqual([(p.name, p.type) for p in parse_module(text).requests[0].parameters], [("c", "Cause?")])
        refused = "scenario r: Mark is not accepted (Mark.c=Blur, OcrReportPhoto1.cause=none, Report=Open)"
        for run, expected in (
            ("run r: Report = Open -> Mark(Glare), Report.Close -> Report = Closed", []),
            ("run r: Report = Open -> Mark(none) -> Report = Open", []),
            ("run r: Report = Open -> Mark(Blur) -> Report = Open", [("SCENARIO_FAILED", refused)]),
            ("run r: Report = Open -> Mark -> Report = Open", [("UNDEFINED", "scenario r: Mark takes 1 argument but is given 0")]),
            ("run r: Report = Open -> Mark(Glow) -> Report = Open", [("UNDEFINED", "scenario r: Glow is not a value of parameter c of Mark")]),
        ):
            with self.subTest(run=run):
                self.assertEqual(self.findings(UNBOUND + mark + run + "\n"), expected)

    def test_conditional_changes_and_values_split_one_clause(self):
        text = CAUSES.replace("scope OcrReportPhoto 1", "scope OcrReportPhoto 2").replace("    id: Text\n", "    id: Text\n    picked: Flag\n")
        text = text.replace("Cause : {Blur, Glare, Crop}", "Cause : {Blur, Glare, Crop}\nFlag : {No, Yes}")
        text += "event MarkPicked(c in Cause) {\n    => all p in OcrReportPhoto: p.picked = Yes => p.cause' = c\n}\n"
        self.assertEqual(self.findings(text), [("OWNERLESS", "MarkPicked has no actor")])
        request = expand(parse_module(text))[0].requests[0]
        self.assertEqual([t.variant for t in request.transitions], list(range(12)))
        module = parse_module(text)
        for language, sentence in (("ko", "다음을 변경한다"), ("en", "MarkPicked changes")):
            self.assertEqual(render(module, check(module), language).count(sentence), 1)

    def test_a_run_gives_the_values_of_the_parameters(self):
        guarded = CAUSES.replace(RECORD, "    c = Blur => reject\n    Report = Open & c != Blur => this.cause' = c\n    else reject\n")
        for run, expected in (
            ("run r: Report = Open -> RecordCause(Glare), Close -> Report = Closed", []),
            ("run r: Report = Open -> RecordCause(none), RecordCause(Crop) -> Report = Open", []),
            ("run r: Report = Open -> RecordCause(Blur) -> Report = Open", [("SCENARIO_FAILED", "scenario r: RecordCause is not accepted in Open")]),
            ("run r: Report = Open -> RecordCause(Glow) -> Report = Open", [("UNDEFINED", "scenario r: Glow is not a value of parameter c of RecordCause")]),
            ("run r: Report = Open -> RecordCause -> Report = Open", [("UNDEFINED", "scenario r: RecordCause takes 1 argument but is given 0")]),
            ("run r: Report = Open -> RecordCause(Blur, Glare) -> Report = Open", [("UNDEFINED", "scenario r: RecordCause takes 1 argument but is given 2")]),
            ("run r: Report = Open -> Close(Blur) -> Report = Closed", [("UNDEFINED", "scenario r: Close takes no argument but is given 1")]),
            ("run r: Report = Open -> Report.RecordCause(Glare), Report.Close -> Report = Closed", []),
            (
                "run r: Report = Open -> Report.RecordCause(Blur) -> Report = Open",
                [("SCENARIO_FAILED", f"scenario r: Report.RecordCause is not accepted in Open (OcrReportPhoto1.cause=none, Report=Open, {CAUSE_VARIABLE}=Blur)")],
            ),
            ("run r: Report = Open -> Report.RecordCause(Glow) -> Report = Open", [("UNDEFINED", "scenario r: Glow is not a value of parameter c of Report.RecordCause")]),
        ):
            with self.subTest(run=run):
                text = guarded if "Report.Record" not in run else guarded.replace("of OcrReportPhoto :", ":").replace("this.cause", "OcrReportPhoto1.cause")
                self.assertEqual(self.findings(text + run + "\n"), expected)
        self.assertEqual(self.error(CAUSES + "run r: Report = Open -> RecordCause() -> Report = Open\n"), "expected a name but found ')'")
        scenario = parse_module(CAUSES + "run r: Report = Open -> RecordCause(Glare), Close -> Report = Closed\n").scenarios[0]
        self.assertEqual((scenario.events, scenario.arguments), (["RecordCause", "Close"], [["Glare"], []]))

    def test_two_parameters_take_every_combination(self):
        text = CAUSES.replace("    cause: Cause? var init none\n", "    cause: Cause? var init none\n    second: Cause? var init none\n")
        text = text.replace("(c in Cause?)", "(c in Cause, d in Cause?)").replace("this.cause' = c", "this.cause' = c & this.second' = d")
        self.assertEqual(self.findings(text + "prop both: reachable all p in OcrReportPhoto: p.cause = Crop & p.second = Glare\n"), [])
        machine = expand(parse_module(text))[0].machines[0]
        self.assertEqual(len([t for t in machine.transitions if t.event == "RecordCause"]), 12)
        partial = text.replace(
            "    Report = Open => this.cause' = c & this.second' = d\n    else reject\n",
            "    Report = Open & d != none => this.cause' = c & this.second' = d\n    Report = Open & c = Blur & d = none => accept\n    Report = Closed => reject\n",
        )
        found = self.findings(partial)
        self.assertEqual([kind for kind, _ in found], ["UNCOVERED"])
        self.assertIn("Report.RecordCause.c=Crop, Report.RecordCause.d=none", found[0][1])
        self.assertIn("(2 combinations)", found[0][1])
        run = "run r: Report = Open -> RecordCause(Crop, none), Close -> Report = Closed\n"
        self.assertEqual(self.findings(text + run), [])

    def test_fair_names_an_event_with_parameters(self):
        fair = CAUSES.replace("(c in Cause?)", "(c in Cause)") + "fair Report.RecordCause\n"
        fair += "prop settles: eventually all p in OcrReportPhoto: p.cause != none | p.Report = Closed\n"
        self.assertEqual(self.findings(fair), [])
        self.assertEqual([kind for kind, _ in self.findings(fair.replace("fair Report.RecordCause\n", ""))], ["ASSERTION_FAILED"])

    def test_the_symbolic_check_agrees_with_enumeration(self):
        for text in (
            CAUSES + reaching("Glare"),
            CAUSES + "prop never_glare: always all p in OcrReportPhoto: p.cause != Glare\n",
            CAUSES.replace("this.cause' = c", "this.cause' = Blur") + reaching("Glare"),
        ):
            with self.subTest(text=text[-60:]):
                listed = [(f.kind, f.line) for f in check(parse_module(text)) if f.kind == "ASSERTION_FAILED"]
                with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
                    solved = [(f.kind, f.line) for f in check(parse_module(text)) if f.kind == "ASSERTION_FAILED"]
                self.assertEqual(solved, listed)

    def test_the_document_names_the_parameter_by_its_set(self):
        guarded = CAUSES.replace(RECORD, "    Report = Open & c = Blur => this.cause' = c\n    Report = Open & c != Blur => this.cause' = none\n    else reject\n")
        module = parse_module(guarded + CAUSES_TEXT)
        korean = render(module, check(module))
        self.assertIn("- 사건 '원인 기록'의 입력: 원인(없음 포함)\n", korean)
        self.assertIn("- '열림' 상태에서 고른 원인이 '흐림'일 때 '원인 기록'이 일어나면 '열림' 상태가 된다. (주체: 정답 편집 권한을 가진 계정) (값 변경: 원인 = 고른 원인)\n", korean)
        self.assertIn("- '열림' 상태에서 고른 원인이 '흐림'이 아닐 때 '원인 기록'이 일어나면 '열림' 상태가 된다. (주체: 정답 편집 권한을 가진 계정) (값 변경: 원인 = 없음)\n", korean)
        english = render(module, check(module), "en")
        self.assertIn("- Input of RecordCause: Cause (or none)\n", english)
        self.assertIn("- In Open when the chosen Cause is Blur, RecordCause moves to Open. (actor: anyone holding EditGroundTruth) (sets: Cause = the chosen Cause)\n", english)
        plain = parse_module(CAUSES + CAUSES_TEXT)
        self.assertEqual(render(plain, check(plain)).count("고른 원인"), 1)
        request = CAUSES.replace(RECORD, "    else reject\n") + "event Mark(c in Cause) @EditGroundTruth {\n    c in {Blur, Glare} => OcrReportPhoto1.cause' = c\n    else reject\n}\n"
        module = parse_module(request + CAUSES_TEXT.replace("}\n", '    Mark "표시"\n}\n'))
        korean = render(module, check(module))
        self.assertIn("### 표시\n\n- 사건 '표시'의 입력: 원인\n- 고른 원인이 '흐림' 또는 '반사'일 때 다음을 변경한다: OcrReportPhoto1.cause = 고른 원인. (주체: 정답 편집 권한을 가진 계정)\n", korean)
        english = render(module, check(module), "en")
        self.assertIn("### Mark\n\n- Input of Mark: Cause\n- When the chosen Cause is one of Blur, Glare, Mark changes OcrReportPhoto1.cause = the chosen Cause.", english)
        run = parse_module(CAUSES + CAUSES_TEXT + "run r: Report = Open -> RecordCause(Glare), Close -> Report = Closed\n")
        self.assertIn("- 사건 순서: 원인 기록(반사), 닫기\n", render(run, check(run)))

    def test_the_document_names_a_field_that_an_event_input_changes_by_its_labels(self):
        marking = BARE + "event Mark(p in OcrReportPhoto, c in Cause) @EditGroundTruth {\n"
        marking += "    p.cause = none & c != Crop => p.cause' = c\n    p.cause = none & c = Crop => p.cause' = Blur\n    p.cause != none => reject\n}\n"
        module = parse_module(marking + CAUSES_TEXT.replace('    Report.RecordCause "원인 기록"\n', '    Mark "표시"\n'))
        korean = render(module, check(module))
        self.assertIn("- 고른 사진의 원인이 없고 고른 원인이 '잘림'이 아닐 때 다음을 변경한다: 고른 사진의 원인 = 고른 원인.", korean)
        self.assertIn("- 고른 사진의 원인이 없고 고른 원인이 '잘림'일 때 다음을 변경한다: 고른 사진의 원인 = 흐림.", korean)
        self.assertIn("- 고른 사진의 원인이 있을 때 받아들이지 않는다.", korean)
        english = render(module, check(module), "en")
        self.assertIn("Mark changes p.cause = the chosen Cause.", english)

    def test_the_draft_names_an_unknown_by_its_label(self):
        text = CAUSES + 'unknown value crop_rule { label "잘림 처리" source "회의록" open yes }\n'
        text = text.replace("Report = Open => this.cause' = c", "Report = Open => this.cause' = c assuming crop_rule")
        module = parse_module(text + CAUSES_TEXT)
        findings = check(module)
        self.assertIn("- UNKNOWN_VALUE: unknown 잘림 처리 has no provisional decision\n", render(module, findings, draft=True))
        self.assertIn("- UNKNOWN_VALUE: unknown crop_rule has no provisional decision\n", render(module, findings, "en", draft=True))

    def test_the_module_is_written_back(self):
        runs = (
            "run r: Report = Open -> RecordCause(Glare), Close -> Report = Closed\n"
            "run s: Report = Open -> Report.RecordCause(none), Report.Close -> Report = Closed\n"
        )
        request = "event Mark(c in Cause, d in Cause?) @EditGroundTruth {\n    c = Blur => reject\n    else accept\n}\n"
        text = CAUSES.replace("of OcrReportPhoto :", ":").replace("this.cause", "OcrReportPhoto1.cause") + request + runs
        printed = to_text(parse_module(text))
        for part in (
            "Report.RecordCause(c in Cause?) @EditGroundTruth {\n    Report = Open => OcrReportPhoto1.cause' = c\n    else reject\n}\n",
            "event Mark(c in Cause, d in Cause?) @EditGroundTruth {\n    c = Blur => reject\n    else accept\n}\n",
            "run r: Report = Open -> RecordCause(Glare), Close -> Report = Closed\n",
            "run s: Report = Open -> Report.RecordCause(none), Report.Close -> Report = Closed\n",
        ):
            self.assertIn(part, printed)
        self.assertEqual(to_text(parse_module(printed)), printed)
        self.assertEqual(check(parse_module(printed)), check(parse_module(text)))

    def test_an_imported_event_with_parameters_takes_part_in_the_exploration(self):
        main = 'module main\nimport "base.pdl"\nprop glare: reachable all p in OcrReportPhoto: p.cause = Glare & p.Report = Open\n'
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "base.pdl").write_text(CAUSES.replace("module photos", "module base"), encoding="utf-8")
            self.assertEqual(check(parse_module(main, root / "main.pdl")), [])
            run = "run r: Report = Open -> RecordCause(Glare), Close -> Report = Closed\n"
            self.assertEqual(check(parse_module(main + run, root / "main.pdl")), [])
            (root / "base.pdl").write_text(CAUSES.replace("module photos", "module base").replace("this.cause' = c", "this.cause' = Blur"), encoding="utf-8")
            self.assertEqual([f.kind for f in check(parse_module(main, root / "main.pdl"))], ["ASSERTION_FAILED"])
            # The parameter of the first file shares its name with the machine of the second, which nothing in main reads.
            gate = "module gate\nactor Keeper\nGate : {Closed, Open} init Closed cyclic\nGate.Turn @Keeper {\n    Gate = Closed => Gate' = Open\n    else reject\n}\n"
            (root / "gate.pdl").write_text(gate, encoding="utf-8")
            named = CAUSES.replace("module photos", "module base").replace("(c in Cause?)", "(Gate in Cause?)")
            named = named.replace("Report = Open => this.cause' = c", "Report = Open & Gate != Blur => this.cause' = Gate")
            (root / "base.pdl").write_text(named, encoding="utf-8")
            both = main.replace('import "base.pdl"\n', 'import "base.pdl"\nimport "gate.pdl"\n')
            kept = without_unread_imports(parse_module(both, root / "main.pdl"))
            self.assertEqual([machine.name for machine in kept.machines], ["Report"])
            self.assertEqual(check(parse_module(both, root / "main.pdl")), [])

    def test_the_example_of_the_reference_builds_clean(self):
        from pdl.reference import reference

        section = reference().split("## Machines and transition relations", 1)[1].split("## Instances and paths", 1)[0]
        example = next(block for block in section.split("```")[1::2] if "RecordCause" in block)
        context = "module m\npermission EditGroundTruth\nactor Worker grants EditGroundTruth\n"
        closing = "Report.Close @EditGroundTruth {\n    Report = Open => Report' = Closed\n    else reject\n}\n"
        self.assertEqual(check(parse_module(context + example + closing)), [])

    def test_the_definition_compares_the_parameters_of_a_machine(self):
        plain = CAUSES.replace("(c in Cause?)", "").replace("this.cause' = c", "this.cause' = Blur")
        modules = [(Path("a.pdl"), parse_module(CAUSES)), (Path("b.pdl"), parse_module(plain.replace("module photos", "module other")))]
        self.assertEqual(
            [(f.kind, f.message) for f in compare(modules) if f.blocking],
            [("INCONSISTENT", "machine Report differs from a.pdl:10: event parameters differ")],
        )
        self.assertEqual(compare([(Path("a.pdl"), parse_module(CAUSES)), (Path("b.pdl"), parse_module(CAUSES.replace("module photos", "module other")))]), [])
        design = "design d\nscreen S @EditGroundTruth {\ntriggers Report.RecordCause, Report.Close\n}\n"
        parsed = syntax.parse(design)
        assert isinstance(parsed, Design)
        self.assertEqual(compare([(Path("a.pdl"), parse_module(CAUSES))], [(Path("d.pdl"), parsed)]), [])


COPIES = """module copies
actor Operator
Flag : {Off, On}
Row key (id) passive {
    id: Text
    flag: Flag fixed
    kept: Flag? var init none
    seen: Flag? var init none
}
scope Row 2
Line of Row : {Absent, Present} init Absent final {Present}
Line.Add @Operator {
    Line = Absent => Line' = Present & this.kept' = this.flag
    else reject
}
event Look @Operator {
    => all r in Row, s in Row: r != s & s.Line = Present => r.seen' = s.flag
}
inv kept_is_flag: all r in Row: r.kept != none => r.kept = r.flag
inv seen_is_other: all r in Row: all s in Row: r != s & r.seen != none => r.seen = s.flag
"""
SEEN_IS_OTHER = "inv seen_is_other: all r in Row: all s in Row: r != s & r.seen != none => r.seen = s.flag\n"
COPIES_ADD = "this.kept' = this.flag"
COPIES_LOOK = "all r in Row, s in Row: r != s & s.Line = Present => r.seen' = s.flag"


class CopiedFieldTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in check(parse_module(text)) if f.blocking]

    def error(self, text: str) -> str:
        with self.assertRaises(PdlSyntaxError) as raised:
            parse_module(text)
        return raised.exception.message

    def test_a_change_copies_the_value_that_a_field_holds_before_the_step(self):
        reached = "".join(f"prop {name}_{value}: reachable all r in Row: r.{name} = {value}\n" for name in ("kept", "seen") for value in ("Off", "On"))
        self.assertEqual(self.findings(COPIES + reached), [])
        literal = COPIES.replace(COPIES_ADD, "this.kept' = On")
        self.assertEqual([kind for kind, _ in self.findings(literal)], ["INVARIANT_VIOLATED"])
        own = COPIES.replace(COPIES_LOOK, "all r in Row, s in Row: s.Line = Present => r.seen' = r.flag")
        self.assertEqual([kind for kind, _ in self.findings(own)], ["INVARIANT_VIOLATED"])

    def test_two_fields_that_a_clause_copies_into_each_other_trade_their_values(self):
        trade = "event Trade @Operator {\n    => all r in Row, s in Row: r != s & r.Line = Present & s.Line = Present => r.kept' = s.kept\n}\n"
        traded = "all r in Row: all s in Row: r != s & r.Line = Present & s.Line = Present => "
        kept = traded + "(r.kept = r.flag & s.kept = s.flag) | (r.kept = s.flag & s.kept = r.flag)"
        text = COPIES.replace("inv kept_is_flag: all r in Row: r.kept != none => r.kept = r.flag\n", "") + trade
        self.assertEqual(self.findings(text + f"inv traded_or_kept: {kept}\n"), [])
        self.assertEqual([kind for kind, _ in self.findings(text + f"inv never_traded: {traded}r.kept = r.flag\n")], ["INVARIANT_VIOLATED"])

    def test_the_copy_example_of_the_reference_builds_clean(self):
        from pdl.reference import reference

        section = reference().split("## Machines and transition relations", 1)[1].split("## Instances and paths", 1)[0]
        example = next(block for block in section.split("```")[1::2] if "event Share" in block)
        module = parse_module("module m\nactor Editor\n" + example)
        self.assertEqual(check(module), [])
        self.assertEqual(module.requests[0].transitions[0].changes[0].others, [("s", "Row")])

    def test_a_copy_is_parsed_as_a_path_and_a_change_binds_several_instances(self):
        module = parse_module(COPIES)
        self.assertEqual(module.machines[0].transitions[0].updates, [("this.kept", "this.flag")])
        condition = And([Atom("r", "!=", "s"), Atom("s.Line", "=", "Present")])
        self.assertEqual(module.requests[0].transitions[0].changes, [Change("r", "Row", "r.seen", "s.flag", condition, [("s", "Row")])])
        three = parse_module(COPIES.replace(COPIES_LOOK, "all r in Row, s in Row, t in Row: r.seen' = t.flag"))
        self.assertEqual(three.requests[0].transitions[0].changes, [Change("r", "Row", "r.seen", "t.flag", None, [("s", "Row"), ("t", "Row")])])

    def test_the_module_with_a_copy_is_written_back(self):
        printed = to_text(parse_module(COPIES))
        self.assertIn(f"Line = Absent => Line' = Present & {COPIES_ADD}", printed)
        self.assertIn(f"=> {COPIES_LOOK}", printed)
        self.assertEqual(to_text(parse_module(printed)), printed)

    def test_a_clause_is_copied_once_for_each_value_of_the_copied_field(self):
        expanded = expand(parse_module(COPIES))[0]
        added = [t for t in expanded.machines[0].transitions if t.event == "Add"]
        self.assertEqual([(t.variant, t.conditions, t.updates) for t in added], [
            (0, [Atom("Row1.flag", "=", "Off")], [("Row1.kept", "Off")]),
            (1, [Atom("Row1.flag", "=", "On")], [("Row1.kept", "On")]),
        ])
        looked = expanded.requests[0].transitions
        self.assertEqual(sorted(dict(t.updates).get("Row1.seen", "") for t in looked), ["", "", "", "Off", "Off", "Off", "On", "On", "On"])
        self.assertEqual(len({t.line for t in looked}), 1)

    def test_a_copy_through_a_reference_that_is_none_changes_nothing(self):
        linked = COPIES.replace("flag: Flag fixed", "flag: Flag fixed\n    other: Row? fixed").replace(COPIES_ADD, "this.kept' = this.other.flag")
        linked = linked.replace("inv kept_is_flag: all r in Row: r.kept != none => r.kept = r.flag", "inv kept_is_flag: all r in Row: r.kept != none => r.kept = r.other.flag")
        self.assertEqual(self.findings(linked + "prop stays_none: reachable all r in Row: r.Line = Present & r.kept = none\n"), [])
        transitions = expand(parse_module(linked))[0].machines[0].transitions
        self.assertIn([], [t.updates for t in transitions if t.event == "Add"])

    def test_two_copies_that_give_one_field_different_values_contradict(self):
        both = COPIES.replace(COPIES_LOOK, "all r in Row, s in Row: r.seen' = s.flag").replace(SEEN_IS_OTHER, "")
        self.assertEqual(self.findings(both), [("CONTRADICTION", "the changes of the clause set Row1.seen to Off and On in one step")])

    def test_the_copied_value_fits_the_field(self):
        required = COPIES.replace("kept: Flag? var init none", "kept: Flag var init Off").replace(COPIES_ADD, "this.kept' = this.seen")
        self.assertIn(("UNDEFINED", "value none of this.seen is not a value of this.kept"), self.findings(required))
        twin = COPIES.replace("Flag : {Off, On}", "Flag : {Off, On}\nTwin : {Off, On}").replace("seen: Flag? var init none", "seen: Twin? var init none")
        self.assertEqual(self.findings(twin.replace(SEEN_IS_OTHER, "")), [("UNDEFINED", "s.flag holds Flag, which is not the type of r.seen")])
        for change, message in (
            ("this.kept' = this.Line", "this.Line is not a field of an instance, so a clause cannot copy it into this.kept"),
            ("this.kept' = this.id", "Row.id has the type Text, which a formula cannot read"),
            ("this.kept' = that.flag", "that in that.flag is not a bound variable or an entity instance"),
        ):
            with self.subTest(change=change):
                self.assertIn(("UNDEFINED", message), self.findings(COPIES.replace(COPIES_ADD, change)))
        unscoped = COPIES.replace(COPIES_LOOK, "all r in Row, s in Crate: r.seen' = s.flag")
        self.assertIn(("UNDEFINED", "entity Crate of the change is not defined"), self.findings(unscoped))

    def test_a_copy_sets_a_field_and_never_a_machine_or_a_counter(self):
        refused = (
            ("Line' = Present & this.kept' = this.flag", "Line' = this.flag", "a clause copies the value of this.flag into a var field of an instance, not into Line"),
            ("Line' = Present & this.kept' = this.flag", "this.Line' = this.flag", "a clause sets Line to a state, not to the value of this.flag"),
            (COPIES_LOOK, "all r in Row, r in Row: r.seen' = r.flag", "the change binds r twice"),
            (COPIES_LOOK, "all r in Row, s in Row: s.seen' = r.flag", "the change of all r in Row sets a machine or a field of r, written as r.<name>"),
        )
        for old, new, message in refused:
            with self.subTest(change=new):
                self.assertIn(message, self.error(COPIES.replace(old, new)))
        state = COPIES.replace(COPIES_LOOK, "all r in Row, s in Row: r != s => r.Line' = s.flag")
        self.assertIn(("UNDEFINED", "a clause sets r.Line to a state, not to the value of s.flag"), self.findings(state))
        parameter = COPIES.replace("event Look @Operator {", "event Look(s in Row) @Operator {")
        self.assertIn("parameter s of Look is bound again by a quantifier of the event", self.error(parameter))

    def test_the_document_shows_a_copy(self):
        labels = 'text {\nRow "행"\nRow.flag "표시"\nRow.kept "보관한 표시"\nRow.seen "본 표시"\nLine "행 상태"\nLine.Add "추가"\nLook "보기"\n}\n'
        module = parse_module(COPIES + labels)
        korean = render(module, check(module))
        self.assertIn("(값 변경: 보관한 표시 = 표시)", korean)
        self.assertIn("행 r, 행 s마다 r가 s가 아니고 s의 행 상태가 'Present'일 때 본 표시 = s의 표시", korean)
        english = render(module, check(module), "en")
        self.assertIn("this.flag", english)
        self.assertIn("every Row r, Row s where r is not s and s.Line is Present: Flag = s.flag", english)
        unconditional = parse_module(COPIES.replace(COPIES_LOOK, "all r in Row: r.seen' = r.flag") + labels)
        self.assertIn("행 r마다 본 표시 = r의 표시", render(unconditional, []))
        self.assertIn("every Row r: Flag = r.flag", render(unconditional, [], "en"))


SPLITS = """module splits
actor Operator
Flag : {Off, On}
Row key (id) passive {
    id: Text
    flag: Flag var init Off
    mark: Flag var init Off
}
scope Row 1
Line of Row : {Absent, Present, Gone} init Absent final {Gone}
Line.Add @Operator {
    Line = Absent => Line' = Present
    else reject
}
Line.Drop @Operator {
    Line = Present => Line' = Gone
    else reject
}
event Sweep @Operator {
    => CHANGES
}
"""


class ClauseSplitTest(unittest.TestCase):
    def swept(self, changes: str) -> list[tuple[list, list[tuple[str, str]]]]:
        request = expand(parse_module(SPLITS.replace("CHANGES", changes)))[0].requests[0]
        return [(transition.conditions, transition.updates) for transition in request.transitions]

    def test_changes_under_one_condition_are_taken_or_left_together(self):
        copies = self.swept("(all r in Row: r.Line = Present => r.flag' = On) & all r in Row: r.Line = Present => r.mark' = On")
        present = Atom("Row1.Line", "=", "Present")
        self.assertEqual(copies, [([present], [("Row1.flag", "On"), ("Row1.mark", "On")]), ([Not(present)], [])])

    def test_conditions_that_name_two_values_of_one_variable_are_never_taken_together(self):
        copies = self.swept("(all r in Row: r.Line = Present => r.flag' = On) & all r in Row: r.Line = Gone => r.mark' = On")
        self.assertEqual(
            [updates for _, updates in copies], [[("Row1.flag", "On")], [("Row1.mark", "On")], []]
        )

    def test_a_condition_that_another_taken_condition_implies_is_never_left(self):
        copies = self.swept("(all r in Row: r.Line = Present => r.flag' = On) & all r in Row: r.Line = Present & r.flag = Off => r.mark' = On")
        self.assertEqual([updates for _, updates in copies], [[("Row1.flag", "On"), ("Row1.mark", "On")], [("Row1.flag", "On")], []])

    def test_conditions_that_the_structure_does_not_relate_keep_every_combination(self):
        copies = self.swept("(all r in Row: r.Line = Present => r.flag' = On) & all r in Row: r.flag = Off => r.mark' = On")
        self.assertEqual(len(copies), 4)

    def test_the_findings_do_not_depend_on_the_combinations_that_are_left_out(self):
        for changes in (
            "(all r in Row: r.Line = Present => r.flag' = On) & all r in Row: r.Line = Gone => r.mark' = On",
            "(all r in Row: r.Line = Present => r.flag' = On) & all r in Row: r.Line = Present => r.flag' = Off",
        ):
            with self.subTest(changes=changes):
                found = [(f.kind, f.message) for f in check(parse_module(SPLITS.replace("CHANGES", changes))) if f.blocking]
                expected = [("CONTRADICTION", "the changes of the clause set Row1.flag to On and Off in one step")] if "Off" in changes.split("&")[1] else []
                self.assertEqual(found, expected)


SLOTS = """
module slots
actor Worker, Debugger
Job key (id) passive { id: Text }
scope Job 3
const slots : 1..2
Analysis of Job : {Queued, Running, Done} init Queued final {Done}
Analysis.Claim @Worker {
    Analysis = Queued & count(j in Job: j.Analysis = Running) < slots => Analysis' = Running
    else ignore
}
Analysis.Finish @Worker {
    Analysis = Running => Analysis' = Done
    else ignore
}
inv within_slots: count(j in Job: j.Analysis = Running) <= slots
"""
BYPASS = "Analysis.Rush @Debugger {\n    Analysis = Queued => Analysis' = Running\n    else reject\n}\n"


class CountTest(unittest.TestCase):
    def blocking(self, text: str) -> list[tuple[str, str]]:
        return [(finding.kind, finding.message) for finding in compile_text(text)[1] if finding.blocking]

    def test_a_guard_on_the_count_keeps_the_limit(self):
        self.assertEqual(self.blocking(SLOTS), [])

    def test_a_clause_that_skips_the_count_breaks_the_limit(self):
        found = self.blocking(SLOTS + BYPASS)
        self.assertEqual([kind for kind, _ in found], ["INVARIANT_VIOLATED"])
        self.assertIn("Job1.Analysis=Running, Job2.Analysis=Running", found[0][1])
        self.assertIn("slots=1", found[0][1])

    def test_the_bound_is_a_number_or_a_counter_on_either_side(self):
        numbered = SLOTS.replace("const slots : 1..2\n", "").replace("< slots", "< 2").replace("<= slots", "<= 2")
        self.assertEqual(self.blocking(numbered), [])
        self.assertEqual([kind for kind, _ in self.blocking(numbered.replace("<= 2", "<= 1"))], ["INVARIANT_VIOLATED"])
        flipped = SLOTS.replace("count(j in Job: j.Analysis = Running) < slots", "slots > count(j in Job: j.Analysis = Running)")
        self.assertEqual(parse_module(flipped).machines[0].transitions, parse_module(SLOTS).machines[0].transitions)
        counter = (
            SLOTS.replace("const slots : 1..2\n", "Pool : {Open} init Open cyclic\nPool.Size : 0..2\n")
            .replace("< slots", "< Size")
            .replace("<= slots", "<= Size")
            + "Pool.Grow @Debugger {\n    Pool = Open & Size < 2 => Size' = Size + 1\n    else ignore\n}\n"
        )
        self.assertEqual(self.blocking(counter), [])

    def test_a_count_ranges_over_an_enum_and_reads_this(self):
        enum = "module m\nactor U\nD : {P, Q} init P final {Q}\nD.Go @U {\nD = P => D' = Q\nelse reject\n}\n"
        self.assertEqual(self.blocking(enum + "inv one: count(s in D: s = D) = 1\n"), [])
        others = SLOTS.replace("count(j in Job: j.Analysis = Running) < slots", "count(j in Job: j != this & j.Analysis = Running) < slots")
        self.assertEqual(self.blocking(others), [])

    def test_a_count_names_a_defined_set_and_compares_with_a_bound(self):
        self.assertEqual(
            self.blocking(SLOTS + "inv typo: count(j in Jobs: j.Analysis = Running) <= 3\n"),
            [("UNDEFINED", "Jobs of the quantifier is not an enum or an entity")],
        )
        compared = "inv two: count(j in Job: j.Analysis = Done) <= count(j in Job: j.Analysis = Running)\n"
        self.assertIn("not with another count", self.blocking(SLOTS + compared)[0][1])
        self.assertEqual([kind for kind, _ in self.blocking(SLOTS.replace("actor Worker", "term count\nactor Worker"))], ["SYNTAX"])

    def test_a_wide_constant_that_only_counts_read_is_checked_up_to_one_past_the_count(self):
        wide = SLOTS.replace("const slots : 1..2", "const slots : 1..1000")
        self.assertEqual(self.blocking(wide), [])
        self.assertIn("slots=1", self.blocking(wide + BYPASS)[0][1])

        def values(text: str) -> list[str]:
            expanded, _ = expand(parse_module(text))
            return next(variable.values for variable in expanded.variables if variable.name == "slots")

        self.assertEqual(values(wide), ["1", "2", "3", "4"])
        self.assertEqual(values(wide.replace("1..1000", "7..1000")), ["7"])
        self.assertEqual(len(values(wide + "run r: Analysis = Queued & slots = 500 -> Claim -> Analysis = Running\n")), 1000)
        self.assertEqual(len(values(wide + "inv some_slot: some n in slots: n = 2\n")), 1000)

    def test_a_count_is_written_back_and_rendered(self):
        module = parse_module(SLOTS)
        text = to_text(module)
        self.assertIn("inv within_slots: count(j in Job: j.Analysis = Running) <= slots", text)
        self.assertEqual(to_text(parse_module(text)), text)
        self.assertIn("- within_slots: `count(j ∈ Job : j.Analysis = Running) ≤ slots`", render(module, check(module)))


class SharedEncodingTest(unittest.TestCase):
    def test_a_formula_that_a_query_holds_twice_is_encoded_once(self):
        encoder = Encoder({"A": ["Off", "On"]})
        environment = {"A": z3.Int("A")}
        part = Atom("A", "=", "On")
        shared: dict = {}
        first = encoder.encode(And([part, part]), environment, None, shared)
        self.assertEqual(len(shared), 2)
        self.assertIs(encoder.encode(part, environment, None, shared), shared[id(part)])
        self.assertTrue(z3.eq(first, encoder.encode(And([part, part]), environment)))

    def test_a_formula_under_a_quantifier_is_encoded_for_each_value(self):
        encoder = Encoder({"A": ["Off", "On"], "Flag": ["Off", "On"]})
        environment = {"A": z3.Int("A")}
        body = Atom("A", "=", "v")
        shared: dict = {}
        encoded = encoder.encode(ForAll("v", "Flag", body), environment, None, shared)
        self.assertNotIn(id(body), shared)
        self.assertTrue(z3.eq(encoded, z3.And(environment["A"] == 0, environment["A"] == 1)))


RACING = """module m
actor Staff
actor Customer
Booking : {Requested, Confirmed, Cancelled} init Requested final {Cancelled}
Lamp : {Off, On} init Off cyclic
Booking.Confirm @Staff {
    Booking = Requested => Booking' = Confirmed
    else reject
}
Booking.Cancel @Customer {
    Booking = Requested | Booking = Confirmed => Booking' = Cancelled
    else reject
}
Lamp.Toggle @Customer {
    Lamp = Off => Lamp' = On
    Lamp = On => Lamp' = Off
}
text {
    Staff "직원"
    Customer "고객"
    Booking "예약"
    Booking.Requested "요청됨"
    Booking.Cancelled "취소됨"
    Booking.Confirm "예약 확정"
    Booking.Cancel "예약 취소"
}
"""


RACING_INSTANCES = """module m
actor Customer
Session key (id) {
    id: Text
}
scope Session 2
Channel : {Web, App}
Login of Session : {Out, In} init Out cyclic
Login.SignIn @Customer {
    Login = Out & Channel = Web => Login' = In
    else reject
}
Login.SignOut @Customer {
    Login = In => Login' = Out
    else reject
}
Login.Expire @time {
    Login = In => Login' = Out
    else reject
}
text {
    Customer "고객"
    Session "세션"
    Channel "접속 경로"
    Login "로그인 상태"
    Login.SignIn "로그인"
    Login.SignOut "로그아웃"
    Login.Expire "만료"
}
"""


class RaceTest(unittest.TestCase):
    def test_two_actors_whose_order_changes_the_outcome_race(self):
        findings = check(parse_module(RACING))
        self.assertEqual(
            [(f.kind, f.blocking, f.level, f.subject) for f in findings], [("RACE", False, "", ("Booking", "Cancel", "Booking", "Confirm"))]
        )
        witness = findings[0].witness
        assert witness is not None
        self.assertEqual([order.outcome for order in witness.orders], [None, {"Booking": "Cancelled"}])
        self.assertEqual(
            narrate(witness, Names(parse_module(RACING), "ko"), "ko"),
            "시작 상태에서 고객의 '예약 취소'와 직원의 '예약 확정'을 함께 요청하면 처리 순서에 따라 결과가 상이하다."
            " '예약 취소'를 먼저 처리하면 '예약 확정'은 처리되지 않는다."
            " '예약 확정'을 먼저 처리하면 예약이 '취소됨'인 상태가 된다.",
        )

    def test_a_race_that_refuses_either_second_event_says_that_the_first_one_wins(self):
        text = (
            "module m\nactor Staff\nactor Customer\nM : {A, B, C} init A final {B, C}\n"
            "M.Go @Staff {\n    M = A => M' = B\n    else reject\n}\n"
            "M.Stop @Customer {\n    M = A => M' = C\n    else reject\n}\n"
        )
        (finding,) = check(parse_module(text))
        assert finding.witness is not None
        self.assertEqual(
            narrate(finding.witness, Names(parse_module(text), "ko"), "ko"),
            "시작 상태에서 Staff의 'Go'와 Customer의 'Stop'를 함께 요청하면 먼저 처리한 요청만 처리된다.",
        )

    def test_a_race_names_the_path_by_its_events_and_ignores_the_values_of_the_guards(self):
        module = parse_module(RACING_INSTANCES)
        races = [finding.witness for finding in check(module) if finding.kind == "RACE" and finding.witness and finding.witness.steps]
        told = [narrate(witness, Names(module, "ko"), "ko") for witness in races]
        self.assertIn(
            "'로그인' 뒤에 시간 경과의 '만료'와 고객의 '로그아웃'을 함께 요청하면 먼저 처리한 요청만 처리된다.",
            told,
        )
        self.assertNotIn("Session", "".join(told))
        self.assertNotIn("(", "".join(told))

    def test_an_order_that_returns_to_the_start_changes_nothing(self):
        text = (
            "module m\nactor Editor\nactor Operator\nCache : {Current, Stale} init Current cyclic\n"
            "Cache.Edit @Editor {\n    Cache = Current => Cache' = Stale\n    else reject\n}\n"
            "Cache.Restart @Operator {\n    Cache = Current | Cache = Stale => Cache' = Current\n}\n"
        )
        (finding,) = check(parse_module(text))
        self.assertIn("Cache: Edit then Cache: Restart changes nothing", finding.message)
        self.assertNotIn("any condition", finding.message)

    def test_a_second_event_whose_clause_reads_fewer_values_is_still_applied(self):
        text = (
            "module m\nactor Editor\nactor Worker\nHeartbeat : {Fresh, Stale}\nMemory : {Forgotten, Remembered}\n"
            "Stop : {Open, Requested} init Open final {Open, Requested}\n"
            "Stop.Request @Editor {\n    Stop = Open & Run = Running => Stop' = Requested\n    else reject\n}\n"
            "Run : {Absent, Running, Cancelled} init Absent final {Cancelled}\n"
            "Run.Start @Editor {\n    Run = Absent => Run' = Running\n    else reject\n}\n"
            "Run.Recover @Worker {\n    Run = Running & Heartbeat = Stale & Stop = Requested => Run' = Cancelled\n"
            "    Run = Running & Heartbeat = Stale & Stop = Open & Memory = Remembered => Run' = Running\n    else ignore\n}\n"
        )
        (finding,) = check(parse_module(text))
        assert finding.witness is not None
        self.assertEqual([order.outcome for order in finding.witness.orders], [{"Stop": "Requested"}, {"Run": "Cancelled", "Stop": "Requested"}])
        self.assertNotIn("refuses", finding.message)
        self.assertEqual(
            narrate(finding.witness, Names(parse_module(text), "ko"), "ko"),
            "'Start' 뒤에 Worker의 'Recover'와 Editor의 'Request'를 함께 요청하면 처리 순서에 따라 결과가 상이하다."
            " 'Recover'를 먼저 처리하면 Run가 'Running'인 상태가 된다. 'Request'를 먼저 처리하면 Run가 'Cancelled'인 상태가 된다.",
        )

    def test_events_of_one_actor_do_not_race(self):
        same = RACING.replace("Booking.Confirm @Staff", "Booking.Confirm @Customer")
        self.assertEqual(check(parse_module(same)), [])

    def test_the_document_lists_each_race(self):
        module = parse_module(RACING)
        document = render(module, check(module), "ko")
        self.assertIn("## 동시 요청\n\n- 시작 상태에서 고객의 '예약 취소'와", document)

    def test_the_document_lists_races_that_read_the_same_once(self):
        module = parse_module(RACING)
        (finding,) = check(module)
        races = render(module, [finding, finding]).split("## 동시 요청\n\n")[1].split("\n\n")[0].splitlines()
        self.assertEqual(len(races), 1)

    def test_a_race_numbers_the_instances_only_when_it_names_several(self):
        module = parse_module(RACING_INSTANCES)
        teller = Teller(Names(module, "ko"), True, ["Session1.Login", "Session2.Login"])
        self.assertEqual(teller.owner("Session1.Login"), "세션 1 로그인 상태")
        self.assertEqual(teller.event(Step("SignOut", "Session2.Login", ["Customer"], {})), "세션 2 로그아웃")
        single = Teller(Names(module, "ko"), True, ["Session1.Login"])
        self.assertEqual(single.owner("Session1.Login"), "로그인 상태")
        self.assertEqual(single.value("", "Session1"), "세션")


CASES = Path(__file__).parent / "cases"


class ScenarioTest(unittest.TestCase):
    def test_the_scenarios_accept_every_clause_and_replay_as_runs(self):
        text = (CASES / "booking" / "booking.pdl").read_text(encoding="utf-8")
        module = parse_module(text)
        plan = generate(module)
        accepted = [scenario for scenario in plan.scenarios if scenario.end is not None]
        clauses = {
            (machine.name, transition.event, transition.line) for machine in module.machines for transition in machine.transitions
        }
        covered = {tuple(name.replace("@", ".").split(".")) for scenario in accepted for name in scenario.covers}
        self.assertEqual({(m, e, int(line)) for m, e, line in covered}, clauses)
        runs = "\n".join(scenario.run for scenario in accepted)
        self.assertTrue(all(scenario.run for scenario in accepted))
        replayed = check(parse_module(text.replace("\ntext {", f"\n{runs}\ntext {{", 1)))
        self.assertEqual([f for f in replayed if f.kind == "SCENARIO_FAILED"], [])

    def test_a_refusal_is_shown_once_for_each_state_and_event_including_a_final_state(self):
        plan = generate(parse_module(RACING))
        refused = [[(step.machine, step.event) for step in scenario.steps] for scenario in plan.scenarios if scenario.end is None]
        self.assertEqual(
            refused,
            [
                [("Booking", "Cancel"), ("Booking", "Confirm")],
                [("Booking", "Cancel"), ("Booking", "Cancel")],
                [("Booking", "Confirm"), ("Booking", "Confirm")],
            ],
        )
        self.assertEqual(
            narrate_refusal(plan.scenarios[-1].steps, Names(parse_module(RACING), "ko"), "ko"),
            "직원의 '예약 확정' 순서로 진행한 뒤 직원의 '예약 확정'을 요청하면 처리되지 않는다.",
        )

    def test_a_copy_of_an_instance_counts_once_and_takes_no_run(self):
        plan = generate(parse_module((CASES / "shop" / "shop.pdl").read_text(encoding="utf-8")))
        accepted = [scenario for scenario in plan.scenarios if scenario.end is not None]
        self.assertEqual(len(accepted), 2)
        self.assertEqual([scenario.run for scenario in accepted], ["", ""])

    def test_a_module_past_the_enumeration_limit_takes_no_scenario(self):
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 1):
            plan = generate(parse_module(RACING))
        self.assertEqual((plan.enumerated, plan.scenarios), (False, []))

    def test_the_command_prints_each_scenario_with_its_run(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "m.pdl"
            path.write_text(RACING, encoding="utf-8")
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                self.assertEqual(main(["scenarios", str(path)]), 0)
            self.assertIn("m: 6 scenarios\n  1. 직원의 '예약 확정' → 고객의 '예약 취소' 순서로 진행하면 예약이 '취소됨'인 상태가 된다.\n", output.getvalue())
            self.assertIn("     run scenario_1: Booking = Requested & Lamp = Off -> Booking.Confirm, Booking.Cancel", output.getvalue())
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                main(["scenarios", str(path), "--format", "json"])
            record = json.loads(output.getvalue())[0]
            self.assertEqual((record["module"], len(record["scenarios"]), record["scenarios"][-1]["run"]), ("m", 6, None))

    def test_moving_a_declaration_keeps_the_scenarios(self):
        text = (CASES / "booking-without-guard" / "booking.pdl").read_text(encoding="utf-8")
        confirm = "Booking.Confirm @Staff {\n    Booking = Requested => Booking' = Confirmed\n    else reject\n}\n"
        moved = text.replace(confirm, "", 1).replace("\ninv ", f"\n{confirm}\ninv ", 1)
        self.assertNotEqual(moved, text)
        self.assertEqual(snapshot_record([generate(parse_module(moved))]), snapshot_record([generate(parse_module(text))]))


class ScenarioSnapshotTest(unittest.TestCase):
    def run_scenarios(self, *arguments: str) -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = main(["scenarios", *arguments])
        return code, output.getvalue()

    def test_the_snapshot_is_written_and_checked_against_the_definition(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "m.pdl").write_text(RACING, encoding="utf-8")
            snapshot = root / "scenarios.json"
            self.assertEqual(self.run_scenarios(str(root / "m.pdl"), "--output", str(snapshot)), (0, f"{snapshot}: written\n"))
            record = json.loads(snapshot.read_text(encoding="utf-8"))
            self.assertEqual(list(record["modules"]), ["m"])
            self.assertEqual((record["modules"]["m"]["enumerated"], len(record["modules"]["m"]["scenarios"])), (True, 6))
            self.assertIn(
                {
                    "steps": [{"event": "Confirm", "machine": "Booking", "actors": ["Staff"], "chosen": {}}],
                    "start": {"Booking": "Requested", "Lamp": "Off"},
                    "end": None,
                },
                [{**entry, "steps": entry["steps"][-1:]} for entry in record["modules"]["m"]["scenarios"] if entry["end"] is None],
            )
            self.assertEqual(self.run_scenarios(str(root), "--check", str(snapshot)), (0, f"{snapshot}: matches the product definition\n"))

    def test_wording_comments_and_order_leave_the_snapshot_unchanged(self):
        changed = (
            RACING.replace("actor Staff\n", "# who confirms\nactor Staff\n")
            .replace('Booking.Confirm "예약 확정"', 'Booking.Confirm "확정"')
            .replace("Booking.Cancel @Customer", "Booking.Close @Customer")
            .replace("Booking.Cancel \"예약 취소\"", "Booking.Close \"예약 취소\"")
        )
        before = snapshot_record([generate(parse_module(RACING))])
        self.assertEqual(snapshot_record([generate(parse_module(changed.replace("Close", "Cancel")))]), before)
        self.assertNotEqual(snapshot_record([generate(parse_module(changed))]), before)

    def test_a_changed_guard_fails_the_check_and_names_each_scenario(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "m.pdl").write_text(RACING, encoding="utf-8")
            snapshot = root / "scenarios.json"
            self.run_scenarios(str(root), "--output", str(snapshot))
            (root / "m.pdl").write_text(RACING.replace("Booking = Requested | Booking = Confirmed =>", "Booking = Requested =>"), encoding="utf-8")
            code, output = self.run_scenarios(str(root), "--check", str(snapshot))
        self.assertEqual(code, 1)
        self.assertIn(
            "m: only in the snapshot: Booking = Requested & Lamp = Off -> Booking.Confirm @Staff, Booking.Cancel @Customer"
            " -> Booking = Cancelled & Lamp = Off\n",
            output,
        )
        self.assertIn("m: only in the definition: Booking = Requested & Lamp = Off -> Booking.Confirm @Staff, Booking.Cancel @Customer -> refused\n", output)
        self.assertTrue(output.endswith(f"{snapshot}: differs from the product definition\n"))

    def test_a_missing_module_and_the_enumeration_limit_are_named(self):
        expected = {"modules": {"gone": {"enumerated": True, "scenarios": []}, "m": {"enumerated": True, "scenarios": []}}}
        actual = {"modules": {"m": {"enumerated": False, "scenarios": []}}}
        self.assertEqual(
            snapshot_differences(expected, actual),
            ["gone: the snapshot has the module and the definition does not", "m: enumerated true in the snapshot, false in the definition"],
        )

    def test_two_modules_of_one_name_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "a.pdl").write_text(RACING, encoding="utf-8")
            (root / "b.pdl").write_text(RACING, encoding="utf-8")
            code, output = self.run_scenarios(str(root), "--output", str(root / "scenarios.json"))
            written = (root / "scenarios.json").exists()
        self.assertEqual((code, written), (1, False))
        self.assertIn(f"{root / 'b.pdl'}: INCONSISTENT the module m is also declared in {root / 'a.pdl'}\n", output)

    def test_an_unreadable_snapshot_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "m.pdl").write_text(RACING, encoding="utf-8")
            (root / "scenarios.json").write_text("[]", encoding="utf-8")
            error = io.StringIO()
            with contextlib.redirect_stderr(error):
                code, _ = self.run_scenarios(str(root), "--check", str(root / "scenarios.json"))
        self.assertEqual(code, 1)
        self.assertIn("cannot read the snapshot", error.getvalue())


STORED = RACING.replace('    Booking.Cancelled "취소됨"\n', '    Booking.Cancelled "취소됨" stored "CANCELLED"\n    Booking.Confirmed stored "CONFIRMED"\n')


class DiffTest(unittest.TestCase):
    def compare(self, old: str, new: str) -> list:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "old").mkdir()
            (root / "new").mkdir()
            (root / "old" / "m.pdl").write_text(old, encoding="utf-8")
            (root / "new" / "m.pdl").write_text(new, encoding="utf-8")
            return compare_trees([root / "old"], [root / "new"])

    def test_an_unchanged_module_is_left_out(self):
        self.assertEqual(self.compare(STORED, STORED), [])

    def test_a_changed_entity_names_its_added_and_removed_fields(self):
        old = "module m\nOrder key (id) passive { id: Text, memo: Text }\n"
        new = "module m\nOrder key (id) passive { id: Text, paid: Text }\n"
        (item,) = self.compare(old, new)
        self.assertEqual([c.detail for c in item.definitions], ["fields added: paid; fields removed: memo"])

    def test_a_removed_state_changes_definitions_reach_outcomes_and_stored_texts(self):
        new = (
            STORED.replace("{Requested, Confirmed, Cancelled}", "{Requested, Cancelled}")
            .replace("    Booking = Requested => Booking' = Confirmed\n", "    Booking = Requested => reject\n")
            .replace("Booking = Requested | Booking = Confirmed =>", "Booking = Requested =>")
            .replace('    Booking.Confirmed stored "CONFIRMED"\n', "")
            .replace('stored "CANCELLED"', 'stored "CANCELED"')
        )
        (item,) = self.compare(STORED, new)
        self.assertEqual(
            [(c.name, c.change, c.detail) for c in item.definitions], [("Booking", "changed", "states removed: Confirmed; the stored texts differ")]
        )
        self.assertEqual([(r.machine, r.added, r.removed) for r in item.reachable or []], [("Booking", [], ["Confirmed"])])
        changed = [(o.machine, o.state, o.event, o.old, o.new) for o in item.outcomes]
        old, new = ["always => Confirmed", "otherwise => reject"], ["always => reject", "otherwise => reject"]
        self.assertIn(("Booking", "Requested", "Confirm", old, new), changed)
        self.assertEqual(
            [(i.name, i.value, i.old, i.new) for i in item.incompatible],
            [("Booking", "Cancelled", "CANCELLED", "CANCELED"), ("Booking", "Confirmed", "CONFIRMED", "")],
        )
        self.assertEqual([f["kind"] for f in item.resolved_findings], ["RACE"])

    def test_a_new_hole_and_a_lower_level_are_reported(self):
        new = STORED.replace("    else reject\n}\nBooking.Cancel", "}\nBooking.Cancel", 1)
        (item,) = self.compare(STORED, new)
        self.assertEqual(item.levels, ("confirmed", "poc"))
        self.assertEqual([f["kind"] for f in item.added_findings], ["UNHANDLED"])

    def test_a_removed_module_takes_every_stored_text_with_it(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "m.pdl").write_text(STORED, encoding="utf-8")
            (root / "empty").mkdir()
            (item,) = compare_trees([root / "m.pdl"], [root / "empty"])
        self.assertEqual((item.status, len(item.incompatible)), ("removed", 2))

    def test_base_reads_a_revision_without_changing_the_repository(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            plans = root / "plans"
            plans.mkdir()
            (plans / "m.pdl").write_text(STORED, encoding="utf-8")
            git = ["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@example.com"]
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-q", "-m", "plan"], check=True)
            (plans / "m.pdl").write_text(STORED.replace('stored "CANCELLED"', 'stored "CANCELED"'), encoding="utf-8")
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                self.assertEqual(main(["diff", str(plans), "--base", "HEAD"]), 0)
            status = subprocess.run(["git", "-C", str(root), "status", "--porcelain"], capture_output=True, text=True).stdout
        self.assertIn("  INCOMPATIBLE Booking.Cancelled stored as CANCELLED is stored as CANCELED\n", output.getvalue())
        self.assertEqual(status, " M plans/m.pdl\n")

    def test_diff_needs_two_paths_or_a_base(self):
        error = io.StringIO()
        with contextlib.redirect_stderr(error):
            self.assertEqual(main(["diff", "a.pdl"]), 1)
        self.assertIn("diff needs an old and a new path", error.getvalue())


class StoredTest(unittest.TestCase):
    def run_stored(self, *arguments: str) -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            code = main(["stored", *arguments])
        return code, output.getvalue()

    def test_the_snapshot_is_written_and_checked_against_the_definition(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "m.pdl").write_text(STORED, encoding="utf-8")
            snapshot = root / "stored.json"
            self.assertEqual(self.run_stored(str(root / "m.pdl"), "--output", str(snapshot))[0], 0)
            self.assertEqual(
                json.loads(snapshot.read_text(encoding="utf-8")),
                {"enums": {}, "machines": {"Booking": {"Cancelled": "CANCELLED", "Confirmed": "CONFIRMED"}}},
            )
            self.assertEqual(self.run_stored(str(root), "--check", str(snapshot)), (0, f"{snapshot}: matches the product definition\n"))
            (root / "m.pdl").write_text(STORED.replace('stored "CONFIRMED"', 'stored "OK"'), encoding="utf-8")
            code, output = self.run_stored(str(root), "--check", str(snapshot))
        self.assertEqual(code, 1)
        self.assertIn("Booking.Confirmed: snapshot CONFIRMED, definition OK\n", output)

    def test_two_modules_that_store_one_name_differently_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "a.pdl").write_text(STORED, encoding="utf-8")
            (root / "b.pdl").write_text(STORED.replace("module m", "module n").replace('stored "CONFIRMED"', 'stored "OK"'), encoding="utf-8")
            code, output = self.run_stored(str(root))
        self.assertEqual(code, 1)
        self.assertIn("INCONSISTENT the stored texts of Booking differ from", output)


NEVER_GLARE = "prop never_glare: always all p in OcrReportPhoto: p.cause != Glare\n"


class NarrativeTest(unittest.TestCase):
    def test_a_counterexample_is_retold_with_labels_actors_and_parameter_values(self):
        module = parse_module(CAUSES + CAUSES_TEXT + NEVER_GLARE)
        witness = check(module)[0].witness
        assert witness is not None
        self.assertEqual(
            witness.steps, [Step("RecordCause", "OcrReportPhoto1.Report", ["EditGroundTruth"], {CAUSE_VARIABLE: "Glare"})]
        )
        self.assertEqual(
            narrate(witness, Names(module, "ko"), "ko"),
            "정답 편집의 '원인 기록' (원인 '반사') 순서로 진행하면 보고가 '열림', 원인이 '반사'인 상태가 된다.",
        )
        self.assertEqual(
            narrate(witness, Names(module, "en"), "en"),
            "After EditGroundTruth: RecordCause (Cause Glare), Report is Open and cause is Glare.",
        )

    def test_a_case_without_events_is_retold_as_a_condition(self):
        module = parse_module(CAUSES + CAUSES_TEXT)
        names = Names(module, "ko")
        self.assertEqual(narrate(Witness({"Cause": "Blur"}, []), names, "ko"), "원인이 '흐림'인 경우이다.")
        self.assertEqual(narrate(Witness({}, []), names, "ko"), "")
        self.assertEqual(narrate(Witness({}, ["M: Go"]), names, "ko"), "M: Go 순서로 진행하면 이 상태에 도달한다.")
        time = Witness({}, [], [Step("Expire", "", [TIME_ACTOR], {})])
        self.assertEqual(narrate(time, names, "ko"), "시간 경과의 'Expire' 순서로 진행하면 이 상태에 도달한다.")
        self.assertEqual(narrate(time, names, "en"), "The state is reached after time: Expire.")
        self.assertEqual(narrate(Witness({"Cause": "Blur"}, []), names, "en"), "When 원인 is 흐림.")

    def test_the_text_output_and_the_draft_show_the_narrative(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "photos.pdl"
            path.write_text(CAUSES + CAUSES_TEXT + NEVER_GLARE, encoding="utf-8")
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                main(["build", str(path), "--draft", "--output", directory])
            self.assertIn("\n    정답 편집의 '원인 기록'", output.getvalue())
            draft = (Path(directory) / "photos.draft.md").read_text(encoding="utf-8")
            self.assertIn("\n  - 정답 편집의 '원인 기록'", draft)

    def test_analysis_enumerates_a_module_that_no_check_enumerates(self):
        module = parse_module(CAUSES)
        expanded = expand(without_unread_imports(module))[0]
        index = Index(expanded)
        check_system(expanded, index)
        analysis = analyze(module)
        self.assertIsNone(index.system)
        assert analysis.system is not None
        start = next(config for config, parent in analysis.system.seen.items() if parent is None)
        chosen = [dict(move.chosen).get(CAUSE_VARIABLE) for move in analysis.system.moves[start]]
        self.assertEqual(chosen, ["Blur", "Glare", "Crop", "none", None])


HELD = """module held
Hold : {Clear, Unpaid}
Row key (id) passive {
    id: Text
    hold_payment: Hold var init Clear
}
scope Row 1
Unpaid : {No, Yes} init No cyclic
Unpaid.Mark @Staff {
    Unpaid = No => Unpaid' = Yes
    else reject
}
Unpaid.Clear @Staff {
    Unpaid = Yes => Unpaid' = No
    else reject
}
Line of Row : {Open, Held} init Open cyclic
Line.Hold @Staff {
    Line = Open => Line' = Held & this.hold_payment' = Unpaid
    else reject
}
Line.Release @Staff {
    Line = Held & this.hold_payment = Unpaid => Line' = Open & this.hold_payment' = Clear
    else reject
}
actor Staff
"""


class ValueNamedLikeAMachineTest(unittest.TestCase):
    def findings(self, text: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in check(parse_module(text))]

    def test_a_value_of_the_compared_field_wins_over_a_machine_of_the_same_name(self):
        self.assertEqual(self.findings(HELD), [])
        reversed_side = HELD.replace("this.hold_payment = Unpaid", "Unpaid = this.hold_payment")
        self.assertEqual(self.findings(reversed_side), [])
        excluded = HELD.replace("this.hold_payment = Unpaid", "this.hold_payment != Unpaid")
        self.assertEqual([kind for kind, _ in self.findings(excluded)], ["TRAP"])

    def test_a_value_of_an_enum_variable_wins_over_a_machine_of_the_same_name(self):
        text = HELD.replace("hold_payment: Hold var init Clear", "flag: Hold fixed").replace(" & this.hold_payment' = Unpaid", "")
        text = text.replace("this.hold_payment = Unpaid => Line' = Open & this.hold_payment' = Clear", "Hold = Unpaid => Line' = Open")
        text += "prop released: reachable all r in Row: r.Line = Open & Hold = Unpaid\n"
        self.assertEqual(self.findings(text), [])

    def test_a_value_wins_over_the_own_copy_of_a_machine_of_the_same_name(self):
        text = HELD.replace("Unpaid : {No, Yes} init No cyclic", "Unpaid of Row : {No, Yes} init No cyclic")
        text = text.replace("Unpaid = No => Unpaid' = Yes", "Unpaid = No & this.hold_payment = Unpaid => Unpaid' = Yes")
        self.assertEqual(self.findings(text), [])
        unreachable = text.replace("this.hold_payment = Unpaid => Unpaid'", "this.hold_payment = Clear & this.hold_payment = Unpaid => Unpaid'")
        self.assertEqual([kind for kind, _ in self.findings(unreachable)], ["UNREACHABLE"])

    def test_the_solver_reads_the_value_too(self):
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            self.assertEqual([kind for kind, _ in self.findings(HELD)], ["TOO_LARGE"])


SETTINGS = """module settings
actor Editor
Ban : {Allowed, Banned}
Setting key (id) passive {
    id: Text
    ban: Ban var init Allowed
}
scope Setting 1
event EditBan(s in Setting, v in Ban) @Editor {
    => s.ban' = v
}
"""
BANNED_ROWS = """module rows
import "settings.pdl"
actor Clerk
Row key (id) passive {
    id: Text
    setting: Setting fixed
}
scope Row 1
Mark of Row : {Clean, Blocked} init Clean cyclic
Mark.Judge @Clerk {
    Mark = Clean & this.setting.ban = Banned => Mark' = Blocked
    Mark = Clean & this.setting.ban = Allowed => ignore
    Mark = Blocked => Mark' = Clean
}
"""


class ImportedFieldChangeTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, settings: str = SETTINGS) -> Module:
        (self.root / "settings.pdl").write_text(settings, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def findings(self, text: str, settings: str = SETTINGS) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in unraced(check(self.parse(text, settings)))]

    def test_an_imported_event_that_changes_a_field_the_module_reads_joins_the_checks(self):
        self.assertEqual(self.findings(BANNED_ROWS), [])
        self.assertEqual([request.name for request in without_unread_imports(self.parse(BANNED_ROWS)).requests], ["EditBan"])
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            self.assertEqual([kind for kind, _ in self.findings(BANNED_ROWS)], ["TOO_LARGE"])

    def test_an_imported_machine_that_changes_a_field_the_module_reads_joins_the_checks(self):
        owned = SETTINGS.replace(
            "event EditBan(s in Setting, v in Ban) @Editor {\n    => s.ban' = v\n}\n",
            "Rule of Setting : {Draft, Live} init Draft cyclic\nRule.Ban @Editor {\n    Rule = Draft => Rule' = Live & this.ban' = Banned\n    Rule = Live => Rule' = Draft & this.ban' = Allowed\n}\n",
        )
        self.assertEqual(self.findings(BANNED_ROWS, owned), [])
        self.assertEqual([machine.name for machine in without_unread_imports(self.parse(BANNED_ROWS, owned)).machines], ["Mark", "Rule"])

    def test_an_imported_event_that_changes_a_field_the_module_does_not_read_stays_out(self):
        unread = BANNED_ROWS.replace("this.setting.ban = Banned", "Mark = Clean").replace(
            "    Mark = Clean & this.setting.ban = Allowed => ignore\n", ""
        )
        self.assertEqual(without_unread_imports(self.parse(unread)).requests, [])


PARTIES = """module parties
actor Clerk
Open : {NoOpen, OpenExists}
Party key (id) passive {
    id: Text
    open: Open
}
scope Party 1
Trade of Party : {Active, Ended} init Active final {Ended}
Trade.End @Clerk {
    Trade = Active & this.open = OpenExists => Trade' = Ended
    else reject
}
"""
REQUESTS = """module requests
import "parties.pdl"
actor Staff
Req key (id) passive {
    id: Text
    party: Party fixed
}
scope Req 1
Request of Req : {Idle, Requested, Done} init Idle final {Done}
Request.Submit @Staff {
    Request = Idle => Request' = Requested
    else reject
}
Request.Finish @Staff {
    Request = Requested => Request' = Done
    else reject
}
prop ended_after_request: always all r in Req: r.party.Trade = Ended => r.Request != Idle
"""
OPEN_DEFINED = """define Party.open {
    (some r in Req: r.party = this & r.Request = Requested) => OpenExists
    else NoOpen
}
"""
OPEN_ASSUMED = (
    "assume open_tracks: all p in Party: (p.open = OpenExists => (some r in Req: r.party = p & r.Request = Requested))"
    " & ((some r in Req: r.party = p & r.Request = Requested) => p.open = OpenExists)\n"
)


class DefineTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, **files: str) -> Module:
        for name, content in {"parties": PARTIES, **files}.items():
            (self.root / f"{name}.pdl").write_text(content, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def findings(self, text: str, **files: str) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in unraced(check(self.parse(text, **files)))]

    def test_a_define_ties_an_imported_field_to_the_state_in_every_step(self):
        self.assertEqual(self.findings(REQUESTS + OPEN_DEFINED), [])
        free = self.findings(REQUESTS)
        self.assertEqual([kind for kind, _ in free], ["ASSERTION_FAILED"])
        assumed = self.findings(REQUESTS + OPEN_ASSUMED)
        self.assertIn(("UNREACHABLE", "state Requested of Req1.Request is never reached once guards and counters are applied"), assumed)
        self.assertEqual(check(parse_module(PARTIES)), [])

    def test_a_module_that_imports_the_define_reads_the_bound_field(self):
        report = 'module report\nimport "main.pdl"\nprop still_bound: always all r in Req: r.party.Trade = Ended => r.Request != Idle\n'
        self.parse(REQUESTS + OPEN_DEFINED)
        (self.root / "main.pdl").write_text(REQUESTS + OPEN_DEFINED, encoding="utf-8")
        self.assertEqual([(f.kind, f.message) for f in unraced(check(parse_module(report, self.root / "report.pdl")))], [])

    def test_a_define_reads_an_imported_machine_of_an_entity_that_nothing_else_reads(self):
        steps = "module steps\nactor U\nFlag : {Yes, No}\nM key (id) passive { id: Text }\nscope M 1\n"
        steps += "St of M : {S0, S1} init S0 cyclic\npred any_s1(): some m in M: m.St = S1\n"
        steps += "St.Go @U {\n    St = S0 => St' = S1\n    else reject\n}\nSt.Back @U {\n    St = S1 => St' = S0\n    else reject\n}\n"
        bound = 'module main\nimport "steps.pdl"\ndefine Flag {\n    (some m in M: m.St = S1) => Yes\n    else No\n}\n'
        self.assertEqual(self.findings(bound, steps=steps), [])
        self.assertEqual(self.findings(bound.replace("(some m in M: m.St = S1)", "any_s1()"), steps=steps), [])
        both = bound.replace("Yes\n    else", "Yes\n    any_s1() => No\n    else")
        self.assertEqual([kind for kind, _ in self.findings(both, steps=steps)], ["CONTRADICTION"])
        # A module that imports the define without reading the variable leaves the define to its file.
        (self.root / "main.pdl").write_text(bound, encoding="utf-8")
        report = parse_module('module report\nimport "main.pdl"\n', self.root / "report.pdl")
        self.assertEqual([(f.kind, f.message) for f in check(report)], [])

    def test_a_define_binds_an_enum_variable(self):
        text = "module desk\nactor Clerk\nDesk : {Staffed, Empty}\n"
        text += "Shift : {Day, Night} init Day cyclic\nShift.Turn @Clerk {\n    Shift = Day => Shift' = Night\n    Shift = Night => Shift' = Day\n}\n"
        text += "Gate : {Shut, Opened} init Shut cyclic\nGate.Open @Clerk {\n    Gate = Shut & Desk = Staffed => Gate' = Opened\n    else reject\n}\n"
        text += "Gate.Close @Clerk {\n    Gate = Opened => Gate' = Shut\n    else reject\n}\n"
        bound = text + "define Desk {\n    Shift = Day => Staffed\n    else Empty\n}\n"
        run = "run open_by_day: Gate = Shut & Shift = Day -> Gate.Open -> Gate = Opened & Shift = Day\n"
        self.assertEqual(self.findings(bound + run), [])
        night = run.replace("Shift = Day", "Shift = Night")
        self.assertEqual([kind for kind, _ in self.findings(bound + night)], ["SCENARIO_FAILED"])
        self.assertEqual([kind for kind, _ in self.findings(text + run)], ["SCENARIO_FAILED"])

    def test_a_define_names_a_field_without_a_mark_and_values_of_its_enum(self):
        fixed = PARTIES.replace("open: Open", "open: Open fixed")
        self.assertIn(
            ("UNDEFINED", "Party.open is a fixed or var field, which only the events set"),
            self.findings(REQUESTS + OPEN_DEFINED, parties=fixed),
        )
        wrong = OPEN_DEFINED.replace("else NoOpen", "else Closed")
        self.assertIn(("UNDEFINED", "Closed is not a value of Party.open"), self.findings(REQUESTS + wrong))
        missing = OPEN_DEFINED.replace("Party.open", "Party.shut")
        self.assertIn(("UNDEFINED", "Party.shut of define is not a field of an entity"), self.findings(REQUESTS + missing))
        machine = OPEN_DEFINED.replace("Party.open", "Request")
        self.assertIn(("UNDEFINED", "Request of define is not an enum variable or a field of an entity"), self.findings(REQUESTS + machine))

    def test_cases_that_name_different_values_and_hold_together_contradict(self):
        overlapping = OPEN_DEFINED.replace("    else NoOpen", "    (some r in Req: r.party = this & r.Request != Idle) => NoOpen\n    else NoOpen")
        found = self.findings(REQUESTS + overlapping)
        self.assertEqual([kind for kind, _ in found if kind == "CONTRADICTION"], ["CONTRADICTION"])
        self.assertTrue(found[0][1].startswith("define Party1.open gives both OpenExists and NoOpen when "))

    def test_a_define_that_reads_itself_is_undefined(self):
        looping = "define Party.open {\n    this.open = NoOpen => OpenExists\n    else NoOpen\n}\n"
        self.assertIn(("UNDEFINED", "define Party.open reads itself"), self.findings(REQUESTS + looping))

    def test_a_define_ends_with_else(self):
        with self.assertRaises(PdlSyntaxError) as raised:
            parse_module("module m\nE : {A, B}\ndefine E {\n    E = A => B\n}\n")
        self.assertEqual(raised.exception.message, "define E ends with else and the value that holds when no case does")

    def test_two_files_that_define_one_field_are_a_duplicate(self):
        other = 'module other\nimport "parties.pdl"\ndefine Party.open {\n    else NoOpen\n}\n'
        text = REQUESTS.replace('import "parties.pdl"', 'import "parties.pdl"\nimport "other.pdl"') + OPEN_DEFINED
        found = self.findings(text, other=other)
        self.assertIn(("DUPLICATE", "define Party.open is defined twice (line 20 and line 3 of other.pdl)"), found)
        self.parse(text, other=other)
        (self.root / "main.pdl").write_text(text, encoding="utf-8")
        plan = load(sorted(self.root.glob("*.pdl")))
        conflicts = [f.message for f in compare(plan.modules) if f.kind == "INCONSISTENT"]
        self.assertEqual(conflicts, ["define Party.open differs from main.pdl:20: a product definition defines a variable once"])

    def test_the_define_joins_the_checks_with_the_machines_it_reads(self):
        kept = without_unread_imports(self.parse(REQUESTS.replace("prop ended_after_request", "prop p") + OPEN_DEFINED))
        self.assertEqual([machine.name for machine in kept.machines], ["Request", "Trade"])

    def test_a_define_prints_back_and_shows_in_the_appendix(self):
        module = self.parse(REQUESTS + OPEN_DEFINED)
        printed = to_text(module, imports=False)
        self.assertIn("define Party.open {\n    (some r in Req: r.party = this & r.Request = Requested) => OpenExists\n    else NoOpen\n}", printed)
        self.assertIn("- Party.open: `", render(module, check(module)))


MEMBERS = """module members
actor Keeper
Member : {Normal, Suspended, Withdrawn} init Normal final {Withdrawn}
Member.Suspend @Keeper {
    Member = Normal => Member' = Suspended
    else reject
}
Member.Resume @Keeper {
    Member = Suspended => Member' = Normal
    else reject
}
Member.Withdraw @Keeper {
    Member in {Normal, Suspended} => Member' = Withdrawn
    else reject
}
Gate : {Closed, Open} init Closed cyclic
Gate.Open @Keeper {
    Gate = Closed & Member != Withdrawn => Gate' = Open
    else reject
}
Gate.Close @Keeper {
    Gate = Open => Gate' = Closed
    else reject
}
"""
ALARMED = """module main
import "members.pdl"
actor Guard
Alarm : {Off, On} init Off cyclic
Alarm.Ring @Guard {
    Alarm = Off & Gate = Open => Alarm' = On
    else reject
}
Alarm.Stop @Guard {
    Alarm = On => Alarm' = Off
    else reject
}
"""


class ImportedReductionTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, members: str = MEMBERS) -> Module:
        (self.root / "members.pdl").write_text(members, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def compared(self, text: str, members: str = MEMBERS) -> tuple[list[Finding], list[Finding]]:
        module = self.parse(text, members)
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = check(module)
        return check(module), plain

    def states(self, text: str, members: str = MEMBERS) -> int:
        system = analyze(self.parse(text, members)).system
        assert system is not None
        return len(system.seen)

    def test_imported_states_that_lead_to_the_same_values_count_once(self):
        self.assertEqual(self.states(ALARMED), 8)
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            self.assertEqual(self.states(ALARMED), 12)
        reduced, plain = self.compared(ALARMED)
        self.assertEqual((reduced, plain), ([], []))

    def test_the_findings_and_their_paths_stay_the_same(self):
        extra = "inv quiet: Alarm = On => Gate = Open\nprop rings: always Alarm = On => can Alarm = Off\n"
        extra += "Alarm.Panic @Guard {\n    Alarm = On & Gate = Closed => Alarm' = Off\n    else reject\n}\n"
        reduced, plain = self.compared(ALARMED + extra)
        self.assertEqual([(f.kind, f.message) for f in reduced], [(f.kind, f.message) for f in plain])
        self.assertEqual([f.kind for f in reduced], ["INVARIANT_VIOLATED"])
        jamming = MEMBERS.replace("{Closed, Open} init Closed cyclic", "{Closed, Open, Jammed} init Closed cyclic")
        jamming += "Gate.Jam @Keeper {\n    Gate = Open & Member = Withdrawn => Gate' = Jammed\n    else reject\n}\n"
        stuck = ALARMED.replace("Alarm = On => Alarm' = Off", "Alarm = On & Gate = Closed => Alarm' = Off")
        reduced, plain = self.compared(stuck + "prop stops: always Alarm = On => can Alarm = Off\n", jamming)
        self.assertEqual([(f.kind, f.message) for f in reduced], [(f.kind, f.message) for f in plain])
        self.assertEqual([f.kind for f in reduced], ["TRAP", "ASSERTION_FAILED"])
        self.assertLess(self.states(stuck, jamming), 18)

    def test_a_module_that_reads_every_imported_value_or_a_fair_imported_event_checks_every_state(self):
        reading = ALARMED + "inv known: Member = Withdrawn => Member = Withdrawn\n"
        self.assertEqual(self.states(reading), 12)
        self.assertEqual(self.states(ALARMED + "fair Member.Resume\n"), 12)

    def test_an_imported_machine_that_reads_a_define_of_the_module_leaves_the_imported_part(self):
        staffed = MEMBERS.replace("Gate = Closed & Member != Withdrawn", "Gate = Closed & Member != Withdrawn & Desk = Staffed")
        staffed = staffed.replace("Member in {Normal, Suspended} =>", "Member in {Normal, Suspended} & Noise in {Calm, Loud} =>")
        staffed += "Desk : {Staffed, Empty}\nNoise : {Calm, Loud} init Calm cyclic\n"
        staffed += "Noise.Toggle @Keeper {\n    Noise = Calm => Noise' = Loud\n    Noise = Loud => Noise' = Calm\n}\n"
        bound = ALARMED + "define Desk {\n    Alarm = Off => Staffed\n    else Empty\n}\ninv quiet: Alarm = On => Gate = Open\n"
        reduced, plain = self.compared(bound, staffed)
        self.assertEqual([(f.kind, f.message) for f in reduced], [(f.kind, f.message) for f in plain])
        self.assertEqual([f.kind for f in reduced], ["INVARIANT_VIOLATED"])
        self.assertEqual(self.states(bound, staffed), 12)
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            self.assertEqual(self.states(bound, staffed), 24)

    def test_fixed_values_that_an_assumption_narrows_are_enumerated_past_the_limit_of_their_combinations(self):
        text = "module tiles\nactor Clerk\nShade : {A, B, C, D, E}\nTile key (id) passive {\n    id: Text\n    shade: Shade fixed\n}\nscope Tile 3\n"
        text += "Flip of Tile : {Down, Up} init Down cyclic\nFlip.Turn @Clerk {\n    Flip = Down & this.shade = A => Flip' = Up\n"
        text += "    Flip = Up => Flip' = Down\n    else reject\n}\n"
        narrowed = text + "assume same: all s in Tile: all t in Tile: s.shade = t.shade\n"
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 50):
            self.assertEqual([f.kind for f in check(parse_module(narrowed))], [])
            # The shades that no statement names stand for each other, which also keeps the combinations under the limit.
            self.assertEqual([f.kind for f in check(parse_module(text))], [])
            with mock.patch("pdl.checks.interchangeable", return_value={}):
                self.assertEqual([f.kind for f in check(parse_module(text))], ["TOO_LARGE"])
        system = analyze(parse_module(narrowed)).system
        assert system is not None
        self.assertEqual(len({config[-3:] for config in system.seen}), 5)

    def test_imported_machines_that_share_no_value_are_grouped_apart(self):
        lamps = MEMBERS.replace("module members", "module lamps").replace("Member", "Lamp").replace("Gate", "Shade").replace("Keeper", "Porter")
        (self.root / "lamps.pdl").write_text(lamps, encoding="utf-8")
        text = ALARMED.replace('import "members.pdl"', 'import "members.pdl"\nimport "lamps.pdl"')
        text = text.replace("Alarm = Off & Gate = Open", "Alarm = Off & Gate = Open & Shade = Open")
        module = self.parse(text)
        # The two imported files reach 36 parts together and 6 each, and the module reaches 32 configurations once they are grouped.
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 33):
            self.assertEqual(check(module), [])
            system = analyze(module).system
            assert system is not None
            self.assertEqual(len(system.seen), 32)
            with mock.patch("pdl.checks.imported_reduction", return_value=None):
                self.assertEqual([f.kind for f in check(module)], ["TOO_LARGE"])

    def test_a_module_that_only_reads_imported_machines_enumerates_nothing(self):
        rules = 'module rules\nimport "members.pdl"\nactor Guard\naction Pass by (Guard)\nDoor {}\npermit Guard Pass Door: Gate = Open\nforbid Guard Pass Door: Gate = Closed\n'
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 0):
            self.assertEqual(check(self.parse(rules)), [])
            self.assertEqual([f.kind for f in check(self.parse(ALARMED))], ["TOO_LARGE"])

    def test_diff_compares_the_states_of_the_machines_of_the_module(self):
        self.assertEqual(reached(self.parse(ALARMED)), {"Alarm": {"Off", "On"}})

    def test_imported_events_that_change_no_read_value_are_taken_first_once_the_states_pass_the_limit(self):
        suspended = MEMBERS.replace("Gate = Closed & Member != Withdrawn", "Gate = Closed & Member = Suspended")
        extra = "inv quiet: Alarm = On => Gate = Open\nprop calm: always Alarm = On => eventually Alarm = Off\n"
        extra += "Alarm.Panic @Guard {\n    Alarm = On & Gate = Closed => Alarm' = Off\n    else reject\n}\n"
        module = self.parse(ALARMED + extra, suspended)
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = [(f.kind, f.message) for f in check(module)]
        # The gate opens only for a suspended member, so each state of the gate stands for both a normal and a suspended member.
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 9):
            found = check(module)
            system = analyze(module).system
            assert system is not None
            self.assertEqual(len(system.seen), 8)
            self.assertEqual(generate(module).scenarios[2].steps[:2], [Step("Suspend", "Member", ["Keeper"], {}), Step("Open", "Gate", ["Keeper"], {})])
            with mock.patch("pdl.checks.imported_reduction", return_value=None):
                self.assertEqual([f.kind for f in check(module)], ["TOO_LARGE", "INVARIANT_VIOLATED", "TOO_LARGE"])
        self.assertEqual([(f.kind, f.message) for f in found], plain)
        self.assertIn("Member: Resume, Member: Suspend can repeat forever", found[1].message)
        self.assertEqual(found[0].witness.path if found[0].witness else [], ["Member: Suspend", "Gate: Open", "Alarm: Ring", "Gate: Close"])

    def test_an_imported_event_that_cannot_repeat_is_not_a_reason_to_stall(self):
        once = MEMBERS.replace("Gate = Closed & Member != Withdrawn", "Gate = Closed & Member = Suspended")
        once = once.replace("Member = Suspended => Member' = Normal", "Member = Suspended & Member = Normal => Member' = Normal")
        extra = "prop calm: always Alarm = On => eventually Alarm = Off\n"
        module = self.parse(ALARMED + extra, once)
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = [(f.kind, f.message) for f in check(module)]
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 8):
            found = [(f.kind, f.message) for f in check(module)]
            with mock.patch("pdl.checks.imported_reduction", return_value=None):
                self.assertIn("TOO_LARGE", [f.kind for f in check(module)])
        self.assertEqual(found, plain)
        self.assertTrue(found[-1][1].endswith("because Gate: Close, Gate: Open can repeat forever"))

    def test_a_class_splits_by_whether_it_can_stay_forever(self):
        # a and b step into c through a step that keeps their label, and d reaches c too but can also step to itself forever.
        edges = {("a",): [("b",)], ("b",): [("c",)], ("c",): [], ("d",): [("d",), ("c",)]}
        labels = {("a",): (0,), ("b",): (0,), ("c",): (1,), ("d",): (0,)}
        classes, diverging = stuttered(list(edges), edges, labels)
        self.assertEqual(classes[("a",)], classes[("b",)])
        self.assertNotEqual(classes[("a",)], classes[("d",)])
        self.assertEqual(diverging, {("d",)})

    def test_alike_parts_of_different_fixed_values_share_a_class(self):
        # A part moves from far to near and then to zero, which alone shows done, and its last position is fixed.
        following = {"far": ("near", "no"), "near": ("zero", "yes")}

        def successors(config, steps):
            if config[0] in following:
                yield None, (*following[config[0]], config[2])

        starts = [("far", "no", "x"), ("near", "no", "y"), ("far", "no", "z")]
        hidden = stuttering_classes([0, 1, 2], starts, [], lambda part: (), {2}, successors)
        self.assertEqual(len(hidden), 8)
        self.assertEqual(len(set(hidden.values())), 1)
        shown = stuttering_classes([0, 1, 2], starts, [], lambda part: part[1], {2}, successors)
        self.assertEqual(len(set(shown.values())), 2)
        self.assertEqual(shown[("far", "no", "x")], shown[("near", "no", "y")])
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 2):
            self.assertEqual(stuttering_classes([0, 1, 2], starts, [], lambda part: part[1], {2}, successors), {})

    def test_imported_values_that_the_module_compares_alike_share_a_label(self):
        checking = Atom("Member", "!=", "Withdrawn")
        label = observation([0, 1], ["Member", "Gate", "Alarm"], [checking, InSet("Gate", ["Open"])], {"Member", "Gate"})
        self.assertEqual(label(("Normal", "Open")), label(("Suspended", "Open")))
        self.assertNotEqual(label(("Normal", "Open")), label(("Withdrawn", "Open")))
        # A comparison with a value outside the part shows the value itself.
        outside = observation([0, 1], ["Member", "Gate", "Alarm"], [Atom("Member", "=", "Alarm")], {"Member"})
        self.assertNotEqual(outside(("Normal", "Open")), outside(("Suspended", "Open")))
        self.assertEqual(outside(("Normal", "Open")), outside(("Normal", "Closed")))

    def test_fixed_values_that_no_statement_names_count_once_for_each_way_they_compare(self):
        text = "module lamps\nactor Clerk\nKind : {A, B, C, D}\n"
        text += "Lamp key (id) passive {\n    id: Text\n    kind: Kind fixed\n}\nSwitch key (id) passive {\n    id: Text\n    kind: Kind fixed\n}\n"
        text += "scope Lamp 1\nscope Switch 1\nLight of Lamp : {Off, On} init Off cyclic\n"
        text += "Light.Toggle @Clerk {\n    Light = Off & (some s in Switch: s.kind = this.kind) => Light' = On\n    Light = On => Light' = Off\n    else reject\n}\n"
        text += "prop lit: reachable some l in Lamp: l.Light = On\n"
        module = parse_module(text)
        self.assertEqual(check(module), [])
        # The lamp and the switch share a kind or not, so 2 of the 16 starts stand for all of them.
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 10):
            self.assertEqual(check(module), [])
            system = analyze(module).system
            assert system is not None
            self.assertEqual(sorted(config[-2:] for config in system.seen if system.seen[config] is None), [("A", "A"), ("A", "B")])
        # A value that a statement names stays apart from the others, which still stand for each other.
        named = parse_module(text.replace("s.kind = this.kind", "s.kind = this.kind & this.kind != D"))
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 10):
            self.assertEqual(check(named), [])
            system = analyze(named).system
            assert system is not None
            starts = sorted(config[-2:] for config in system.seen if system.seen[config] is None)
            self.assertEqual(starts, [("A", "A"), ("A", "B"), ("A", "D"), ("D", "A"), ("D", "D")])

    def test_values_that_a_statement_lists_together_are_swapped_only_with_each_other(self):
        text = "module kinds\nKind : {A, B, C, D, E}\nItem key (id) passive {\n    id: Text\n    kind: Kind fixed\n}\nscope Item 2\n"
        text += "assume listed: all i in Item: i.kind in {A, B, C} | i.kind = E\n"
        expanded, _ = expand(parse_module(text))
        swaps = interchangeable(expanded, Index(expanded))
        self.assertEqual(swaps, {"A": ["A", "B", "C"], "B": ["A", "B", "C"], "C": ["A", "B", "C"]})
        self.assertTrue(first_of_swaps(["E", "A", "D", "B"], swaps))
        self.assertFalse(first_of_swaps(["B", "A"], swaps))

    def test_an_unreachable_own_state_stays_unreachable(self):
        never = ALARMED.replace("Alarm = Off & Gate = Open", "Alarm = Off & Gate = Open & Gate = Closed")
        reduced, plain = self.compared(never)
        self.assertEqual([(f.kind, f.message) for f in reduced], [(f.kind, f.message) for f in plain])
        self.assertIn("UNREACHABLE", [f.kind for f in reduced])

    def test_a_group_too_large_to_enumerate_is_grouped_by_its_lower_layer_and_each_party(self):
        (self.root / "parties.pdl").write_text(SWEEP_PARTIES, encoding="utf-8")
        failing = SWEEPING + "prop never_both_swept: always !(all p in Party: p.Deal = Swept) | Alarm = Off\n"
        for text in (SWEEPING, failing):
            module = parse_module(text, self.root / "main.pdl")
            with mock.patch("pdl.checks.imported_reduction", return_value=None):
                plain = [(f.kind, f.message) for f in unraced(check(module))]
                full = analyze(module).system
            # The member, the note, and two deals take 240 values together, and their classes combine to 48 nodes.
            with mock.patch("pdl.checks.SYSTEM_LIMIT", 100):
                reduced = [(f.kind, f.message) for f in unraced(check(module))]
                system = analyze(module).system
                with mock.patch("pdl.checks.composite_classes", return_value=None):
                    self.assertIn("TOO_LARGE", [f.kind for f in check(module)])
            assert system is not None and full is not None
            self.assertEqual(reduced, plain)
            self.assertEqual((len(system.seen), len(full.seen)), (64, 480))
        self.assertEqual(plain[0][0], "ASSERTION_FAILED")
        self.assertIn("Sweep", plain[0][1])

    def test_the_lower_layer_holds_the_lowest_machines_below_the_parties(self):
        (self.root / "parties.pdl").write_text(SWEEP_PARTIES, encoding="utf-8")
        (self.root / "lamps.pdl").write_text(LAMPS, encoding="utf-8")
        module = parse_module(LIT, self.root / "main.pdl")
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = [(f.kind, f.message) for f in unraced(check(module))]
        # The lamp reads both deals, which read the member, so the member and the note form the lower layer of 15 values.
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 60):
            self.assertEqual([(f.kind, f.message) for f in unraced(check(module))], plain)
            system = analyze(module).system
            assert system is not None
            self.assertEqual(len(system.seen), 16)
            # The member, the note, and the deals take 240 values, which pass the limit as one lower layer.
            widest = composite.lower_layers
            with mock.patch("pdl.composite.lower_layers", side_effect=lambda *arguments: widest(*arguments)[-1:]):
                self.assertIn("TOO_LARGE", [f.kind for f in check(module)])

    def test_the_conditions_of_a_step_split_where_they_share_no_chosen_value(self):
        def check_formula(formula, assignment):
            return evaluate(formula, assignment, {}, Index(parse_module("module m\n")))

        first = Atom("Party1.picked", "=", "Yes")
        second = Atom("Party2.picked", "=", "Yes")
        every = [{"Party1.picked": a, "Party2.picked": b} for a in ("Yes", "No") for b in ("Yes", "No")]
        pieces = split_conditions([And([first, Atom("Party1.Deal", "=", "Open")]), second], [], every, {"Party1.Deal"}, check_formula)
        assert pieces is not None
        self.assertEqual([piece.names for piece in pieces], [frozenset(), frozenset({"Party1.Deal"}), frozenset()])
        self.assertTrue(pieces[0].holds({}, {}))
        self.assertTrue(pieces[1].holds({"Party1.Deal": "Open"}, {}))
        self.assertFalse(pieces[1].holds({"Party1.Deal": "Idle"}, {}))
        # A fact that ties the two choices leaves one piece, because each piece cannot choose on its own.
        tied = [combination for combination in every if combination["Party1.picked"] != combination["Party2.picked"]]
        joined = split_conditions([first, second], [], tied, set(), check_formula)
        assert joined is not None
        self.assertEqual(len(joined), 1)
        self.assertFalse(joined[0].holds({}, {}))
        self.assertIsNone(split_conditions([first], [], [], set(), check_formula))


SWEEP_PARTIES = """module parties
actor Keeper
Member : {Normal, Suspended, Withdrawn} init Normal final {Withdrawn}
Member.Suspend @Keeper {
    Member = Normal & Note = Fifth => Member' = Suspended
    else reject
}
Member.Resume @Keeper {
    Member = Suspended => Member' = Normal
    else reject
}
Member.Withdraw @Keeper {
    Member in {Normal, Suspended} => Member' = Withdrawn
    else reject
}
Note : {First, Second, Third, Fourth, Fifth} init First cyclic
Note.Turn @Keeper {
    Note = First & Member != Withdrawn => Note' = Second
    Note = Second & Member != Withdrawn => Note' = Third
    Note = Third & Member != Withdrawn => Note' = Fourth
    Note = Fourth & Member != Withdrawn => Note' = Fifth
    Note = Fifth & Member != Withdrawn => Note' = First
    else reject
}
Party key (id) {
    id: Text
}
scope Party 2
Deal of Party : {Idle, Open, Closed, Swept} init Idle cyclic
Deal.Open @Keeper {
    Deal = Idle & Member != Withdrawn => Deal' = Open
    else reject
}
Deal.Close @Keeper {
    Deal = Open => Deal' = Closed
    else reject
}
Deal.Reset @Keeper {
    Deal in {Closed, Swept} & Member = Normal => Deal' = Idle
    else reject
}
event Sweep @Keeper {
    (all p in Party: p.Deal = Open) => (all p in Party: p.Deal' = Swept)
    else reject
}
"""
SWEEPING = """module main
import "parties.pdl"
actor Guard
Alarm : {Off, On} init Off cyclic
Alarm.Ring @Guard {
    Alarm = Off & (some p in Party: p.Deal = Swept) => Alarm' = On
    else reject
}
Alarm.Stop @Guard {
    Alarm = On => Alarm' = Off
    else reject
}
prop rings: reachable Alarm = On
prop calm: always Alarm = On => can Alarm = Off
"""
LAMPS = """module lamps
import "parties.pdl"
actor Lighter
Lamp : {Dark, Lit} init Dark cyclic
Lamp.Light @Lighter {
    Lamp = Dark & (some p in Party: p.Deal = Swept) => Lamp' = Lit
    else reject
}
Lamp.Dim @Lighter {
    Lamp = Lit => Lamp' = Dark
    else reject
}
"""
LIT = """module main
import "lamps.pdl"
actor Guard
Alarm : {Off, On} init Off cyclic
Alarm.Ring @Guard {
    Alarm = Off & Lamp = Lit => Alarm' = On
    else reject
}
Alarm.Stop @Guard {
    Alarm = On => Alarm' = Off
    else reject
}
prop rings: reachable Alarm = On
prop calm: always Alarm = On => can Alarm = Off
"""
BADGED = ALARMED + """Badge : {Clear, Flagged} init Clear cyclic
Badge.Reset @Guard {
    Badge = Flagged => Badge' = Clear
    else reject
}
on Member.Withdraw {
    Gate = Open => Badge' = Flagged as flag
}
"""
CLOSING = MEMBERS + """event CloseGate @Keeper {
    Gate = Open => Gate' = Closed
    else reject
}
"""
CLOSED_ON_STOP = ALARMED.replace("Alarm = On => Alarm' = Off", "Alarm = On => Alarm' = Off & CloseGate")
LOCKING = """Lock : {Unlocked, Locked} init Unlocked cyclic
Lock.Unlock @Keeper {
    Lock = Locked => Lock' = Unlocked
    else reject
}
event LockGate @Keeper {
    Lock = Unlocked => Lock' = Locked
    else reject
}
"""
LOCKED_ON_STOP = """module main
import "members.pdl"
actor Guard
Alarm : {Off, On} init Off cyclic
Alarm.Ring @Guard {
    Alarm = Off & Lock = Unlocked => Alarm' = On
    else reject
}
Alarm.Stop @Guard {
    Alarm = On & Lock = Unlocked => Alarm' = Off & LockGate
    else reject
}
prop locked_quiet: always Lock = Locked => Alarm = Off
"""


class CompositionTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def parse(self, text: str, members: str = MEMBERS) -> Module:
        (self.root / "members.pdl").write_text(members, encoding="utf-8")
        return parse_module(text, self.root / "main.pdl")

    def kinds(self, text: str, members: str = MEMBERS) -> list[tuple[str, str]]:
        return [(f.kind, f.message) for f in unraced(check(self.parse(text, members)))]

    def test_a_reaction_changes_the_module_in_the_step_of_the_imported_event(self):
        found = self.kinds(BADGED + "prop never_flagged: always Badge = Clear\n")
        self.assertEqual(len(found), 1)
        kind, message = found[0]
        self.assertEqual(kind, "ASSERTION_FAILED")
        self.assertIn("Gate: Open -> Member: Withdraw", message)
        self.assertIn("Badge=Flagged", message)
        # The reaction applies only when its guard holds before the step, so a closed gate keeps the badge clear.
        self.assertEqual(self.kinds(BADGED + "prop gated: always Badge = Flagged => Member = Withdrawn\n"), [])

    def test_the_imported_file_checks_its_event_without_the_reaction(self):
        self.parse(BADGED)
        self.assertEqual(unraced(check(parse_module(MEMBERS, self.root / "members.pdl"))), [])

    def test_the_grouping_of_imported_states_keeps_the_findings_of_a_reaction(self):
        text = BADGED + "prop never_flagged: always Badge = Clear\nprop flags_open: always Badge = Flagged & Alarm = Off => can Gate = Closed\n"
        module = self.parse(text)
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = [(f.kind, f.message) for f in check(module)]
            full = analyze(module).system
        reduced = [(f.kind, f.message) for f in check(module)]
        self.assertEqual(reduced, plain)
        system = analyze(module).system
        assert system is not None and full is not None
        # A suspended and a normal member lead to the same values, and the withdrawal that flags the badge tells both from a withdrawn member.
        self.assertEqual((len(system.seen), len(full.seen)), (12, 16))
        # Only a suspended member can withdraw here, so the shadows tell a normal member apart from a suspended one.
        suspended = MEMBERS.replace("Member in {Normal, Suspended} => Member' = Withdrawn", "Member = Suspended => Member' = Withdrawn")
        reduced = [(f.kind, f.message) for f in check(self.parse(text, suspended))]
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = [(f.kind, f.message) for f in check(self.parse(text, suspended))]
            full = analyze(self.parse(text, suspended)).system
        self.assertEqual(reduced, plain)
        system = analyze(self.parse(text, suspended)).system
        assert system is not None and full is not None
        self.assertEqual(len(system.seen), len(full.seen))

    def test_changes_that_reactions_add_to_one_step_agree(self):
        clashing = BADGED + "on Member.Withdraw {\n    => Badge' = Clear\n}\n"
        found = self.kinds(clashing)
        self.assertIn(("CONTRADICTION", "the changes that the reactions add to Withdraw set Badge to Clear and Flagged in one step"), found)

    def test_a_reaction_names_an_imported_event(self):
        own = BADGED + "on Badge.Reset {\n    => Alarm' = Off\n}\non Member.Vanish {\n    => Badge' = Clear\n}\n"
        found = self.kinds(own)
        self.assertIn(("UNDEFINED", "Badge.Reset belongs to the module, whose clauses set its machines with their own changes"), found)
        self.assertIn(("UNDEFINED", "Member.Vanish that on names is not an event of an imported machine"), found)
        refused = BADGED.replace("Badge' = Flagged as flag", "Gate' = Closed")
        self.assertIn(
            ("UNDEFINED", "Gate is refused, because machine Gate is imported and a module changes only the machines it declares"),
            self.kinds(refused),
        )

    def test_a_reaction_only_adds_changes(self):
        for body, message in (
            ("Gate = Open => reject", "a reaction to Member.Withdraw only adds changes, so it takes no reject"),
            ("else ignore", "a reaction to Member.Withdraw only adds changes, so it takes no else"),
            ("=> Badge' = Flagged @Guard", "a reaction to Member.Withdraw happens in the step of that event, so its clauses name no actor"),
            ("=> Badge' = Flagged & CloseGate", "a reaction to Member.Withdraw sets machines and var fields, so it sets no counter and applies no event"),
        ):
            with self.subTest(body=body), self.assertRaises(PdlSyntaxError) as raised:
                self.parse(ALARMED + "Badge : {Clear, Flagged} init Clear cyclic\non Member.Withdraw {\n    " + body + "\n}\n")
            self.assertEqual(raised.exception.message, message)

    def test_a_clause_of_a_reaction_names_declared_unknowns(self):
        assumed = BADGED.replace("Badge' = Flagged as flag", "Badge' = Flagged assuming badge_rule as flag")
        self.assertIn(("UNDEFINED", "assumption badge_rule of the reaction to Member.Withdraw is not declared as unknown"), self.kinds(assumed))
        declared = assumed + 'unknown value badge_rule { label "배지 규칙" source "회의록" provisional "표시" }\n'
        self.assertEqual(self.kinds(declared), [("UNVERIFIED", "badge_rule is provisional and unverified")])

    def test_an_applied_event_applies_the_events_that_it_applies(self):
        (self.root / "base.pdl").write_text(
            "module base\nactor Keeper\nLock : {Unlocked, Locked} init Unlocked cyclic\n"
            "Lock.Unlock @Keeper {\n    Lock = Locked => Lock' = Unlocked\n    else reject\n}\n"
            "event LockGate @Keeper {\n    Lock = Unlocked => Lock' = Locked\n    else reject\n}\n",
            encoding="utf-8",
        )
        middle = MEMBERS.replace("module members\n", 'module members\nimport "base.pdl"\n').replace("actor Keeper\n", "")
        middle += "event Shut @Keeper {\n    Gate = Open => Gate' = Closed & LockGate\n    else reject\n}\n"
        text = ALARMED.replace("Alarm = On => Alarm' = Off", "Alarm = On & Gate = Open & Lock = Unlocked => Alarm' = Off & Shut")
        text = text.replace("Alarm = Off & Gate = Open", "Alarm = Off & Gate = Open & Lock = Unlocked")
        text += "prop locked_quiet: always Lock = Locked => Alarm = Off\n"
        # The gate locks only in the step that stops the alarm, through the event that the applied event applies.
        self.assertNotIn("ASSERTION_FAILED", [kind for kind, _ in self.kinds(text, middle)])
        self.assertIn("ASSERTION_FAILED", [kind for kind, _ in self.kinds(text.replace(" & Shut", ""), middle)])

    def test_a_hidden_value_from_which_a_reacted_event_happens_keeps_the_reaction(self):
        suspended = MEMBERS.replace("Member in {Normal, Suspended} => Member' = Withdrawn", "Member = Suspended => Member' = Withdrawn")
        text = ALARMED + "Badge : {Clear, Flagged} init Clear cyclic\nBadge.Reset @Guard {\n    Badge = Flagged => Badge' = Clear\n    else reject\n}\n"
        text += "on Member.Withdraw {\n    => Badge' = Flagged\n}\nprop flagged: reachable Badge = Flagged & Alarm = On\n"
        module = self.parse(text, suspended)
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = [(f.kind, f.message) for f in unraced(check(module))]
        # A normal and a suspended member share a class, and only the suspended one withdraws, which flags the badge.
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 12):
            reduced = [(f.kind, f.message) for f in unraced(check(module))]
            system = analyze(module).system
        assert system is not None
        self.assertEqual(reduced, plain)
        self.assertEqual(len(system.seen), 12)

    def test_a_reaction_of_an_imported_file_keeps_the_event_that_it_answers_apart(self):
        (self.root / "badged.pdl").write_text(BADGED.replace("module main", "module badged"), encoding="utf-8")
        self.parse(BADGED)
        text = 'module outer\nimport "badged.pdl"\nprop flagged: reachable Badge = Flagged\nprop clears: always Badge = Flagged => can Badge = Clear\n'
        module = parse_module(text, self.root / "outer.pdl")
        with mock.patch("pdl.checks.imported_reduction", return_value=None):
            plain = [(f.kind, f.message) for f in unraced(check(module))]
        # The badge leaves the group of the member, the gate, and the alarm, which then count once for each class.
        with mock.patch("pdl.checks.SYSTEM_LIMIT", 6):
            reduced = [(f.kind, f.message) for f in unraced(check(module))]
            system = analyze(module).system
        assert system is not None
        self.assertEqual(reduced, plain)
        self.assertEqual(len(system.seen), 6)

    def test_a_computed_value_names_an_imported_machine_that_no_rule_reads_by_its_label(self):
        text = ALARMED.replace("Alarm = Off & Gate = Open", "Alarm = Off")
        text += 'Post key (id) passive {\n    id: Text\n}\nscope Post 1\nderive Watched of Post : Bool from Gate\ntext {\n    Post "초소"\n    Watched "감시 여부"\n}\n'
        module = self.parse(text, MEMBERS + 'text {\n    Gate "출입문"\n}\n')
        self.assertIn("- 감시 여부는 초소의 계산값(Bool)이며 출입문에서 계산한다.\n", render(module, check(module)))

    def test_a_module_that_imports_a_reaction_takes_it_too(self):
        (self.root / "badged.pdl").write_text(BADGED.replace("module main", "module badged"), encoding="utf-8")
        self.parse(BADGED)
        outer = parse_module('module outer\nimport "badged.pdl"\nprop never_flagged: always Badge = Clear\n', self.root / "outer.pdl")
        self.assertEqual([f.kind for f in unraced(check(outer))], ["ASSERTION_FAILED"])

    def test_a_clause_applies_an_imported_event_in_its_step(self):
        locking = MEMBERS + LOCKING
        self.assertEqual(self.kinds(LOCKED_ON_STOP, locking), [])
        # The imported file checks the event on its own, where it can lock the gate while the alarm rings.
        self.assertEqual(unraced(check(parse_module(locking, self.root / "members.pdl"))), [])
        # A module that does not apply the event lets it happen on its own, so the gate can lock while the alarm rings.
        found = self.kinds(LOCKED_ON_STOP.replace(" & LockGate", ""), locking)
        self.assertEqual(found, [("ASSERTION_FAILED", "assertion locked_quiet fails after: Alarm: Ring -> LockGate (Alarm=On, Lock=Locked)")])
        self.assertIn(
            ("UNDEFINED", "LockGate that the clause applies is not an event without a machine"),
            self.kinds(LOCKED_ON_STOP, locking.replace("event LockGate", "event Unused")),
        )

    def test_an_applied_event_that_refuses_contradicts_the_clause(self):
        found = self.kinds(CLOSED_ON_STOP, CLOSING)
        self.assertEqual(found[0], ("CONTRADICTION", "the clause of Alarm.Stop applies CloseGate, which refuses when Alarm=On, Gate=Closed"))
        # The alarm cannot stop once the gate closes, because the gate closes only when the alarm stops.
        self.assertEqual([kind for kind, _ in found[1:]], ["TRAP"])

    def test_a_clause_applies_an_event_of_another_file_without_parameters(self):
        own = ALARMED + "event Hush @Guard {\n    => Alarm' = Off\n}\nAlarm.Calm @Guard {\n    Alarm = On => Hush\n    else reject\n}\n"
        self.assertIn(
            ("UNDEFINED", "Hush belongs to the file of the clause, which sets what the event sets with its own changes"), self.kinds(own)
        )
        chosen = CLOSING.replace("event CloseGate @Keeper", "Reason : {Rain, Wind}\nevent CloseGate(r in Reason) @Keeper")
        self.assertIn(
            ("UNDEFINED", "CloseGate that the clause applies takes parameters, which a clause cannot give"), self.kinds(CLOSED_ON_STOP, chosen)
        )
        with self.assertRaises(PdlSyntaxError) as raised:
            self.parse(ALARMED.replace("Alarm = On => Alarm' = Off", "Alarm = On => Gate.Open"))
        self.assertEqual(raised.exception.message, "a clause applies an event without a machine by its name, not Gate.Open")

    def test_the_document_lists_the_reactions_and_the_applied_events(self):
        tagged = BADGED + 'text {\n    Member.Withdraw.flag why "탈퇴하면 표시한다." source "회원 규칙 8절"\n}\n'
        module = self.parse(tagged)
        document = render(module, check(module))
        self.assertIn("## 가져온 사건의 반응", document)
        self.assertIn("### Member의 'Withdraw'\n\n- Gate가 'Open'일 때 다음을 변경한다: Badge = Flagged.\n  - 근거: 탈퇴하면 표시한다.\n  - 출처: 회원 규칙 8절", document)
        self.assertIn("- 다른 사건이 변경: Member의 'Withdraw' -> Flagged", document)
        applied = self.parse(CLOSED_ON_STOP, CLOSING)
        self.assertIn("(함께 적용하는 사건: 'CloseGate')", render(applied, check(applied)))


if __name__ == "__main__":
    unittest.main()
