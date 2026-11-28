import Oeis.Statements
import Lean

/-!
# No statement rests on an axiom the goal does not permit

A statement that rests on `sorryAx`, or on any axiom outside the goal's list, cannot be answered:
every proof of it, and every refutation, would rest on that axiom and be refused. This file makes
the build fail if one is offered. Written by tools/import_oeis.py from proving-ground/goal.toml.
-/

open Lean Elab Command in
/-- Fails if a named statement rests on an axiom outside the permitted ones. -/
elab "#statements_rest_only_on_permitted_axioms " ids:ident* : command => do
  let permitted := [``propext, ``Quot.sound, ``Classical.choice]
  let mut bad : Array String := #[]
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    for a in (← Lean.collectAxioms n) do
      unless permitted.contains a do bad := bad.push s!"{n} rests on {a}"
  unless bad.isEmpty do throwError "{bad.size} statements cannot be answered:\n{"\n".intercalate bad.toList}"
  logInfo m!"{ids.size} statements rest only on the permitted axioms"

#statements_rest_only_on_permitted_axioms
  OeisGoal.a40_conjecture.Statement
  OeisGoal.a5132_conjecture.Statement
  OeisGoal.a38098_conjecture1.Statement
  OeisGoal.a38098_conjecture2.Statement
  OeisGoal.a67599_conjecture.Statement
  OeisGoal.a72200_conjecture.Statement
  OeisGoal.a86766_conjecture1.Statement
  OeisGoal.a86766_conjecture2.Statement
  OeisGoal.a86766_conjecture3.Statement
  OeisGoal.a101779_conjecture.Statement
  OeisGoal.a108569_conjecture.Statement
  OeisGoal.a110835_conjecture.Statement
  OeisGoal.a114216_conjecture.Statement
  OeisGoal.a120424_conjecture1.Statement
  OeisGoal.a120424_conjecture2.Statement
  OeisGoal.a167918_conjecture_infinite.Statement
  OeisGoal.a167918_conjecture1.Statement
  OeisGoal.a167918_conjecture2.Statement
  OeisGoal.a190969_conjecture_1.Statement
  OeisGoal.a190969_conjecture_2.Statement
  OeisGoal.a214560_conjecture.Statement
  OeisGoal.a219838_conjecture_1.Statement
  OeisGoal.a219838_conjecture_2.Statement
  OeisGoal.a219838_conjecture_3.Statement
  OeisGoal.a230241_conjecture.Statement
  OeisGoal.a233549_conjecture_1.Statement
  OeisGoal.a233549_conjecture_2.Statement
  OeisGoal.a233549_conjecture_3.Statement
  OeisGoal.a237578_conjecture_1.Statement
  OeisGoal.a237578_conjecture_2.Statement
  OeisGoal.a237578_conjecture_3.Statement
  OeisGoal.a245212_conjecture.Statement
  OeisGoal.a262781_conjecture_1.Statement
  OeisGoal.a262781_conjecture_2.Statement
  OeisGoal.a262781_conjecture_3.Statement
