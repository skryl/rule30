import Rule30
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-!
Extract direct uses of the single seed, its packed implementation
and its moving clock from *elaborated* statements and bodies. Run
  lake env lean tests/PrizeReview.lean
after lake build. A hit is a lead for reviewing the hypotheses, not
a claim about the fixed center. Generic row lemmas need separate review.
-/
open Lean Elab Command

private def relevant (n : Name) : Bool :=
  n == `Rule30.Counter.one || n == `Rule30.Counter.orbit ||
  n == `Rule30.Counter.read || n == `Rule30.Counter.tap ||
  n == `Rule30.Counter.flip || n == `Rule30.Counter.scan ||
  n == `Rule30.Counter.read_eq || n == `Rule30.Center.single

private def refs (e : Expr) : String :=
  String.intercalate "," ((e.getUsedConstants.filter relevant).toList.map toString)

set_option maxHeartbeats 800000000 in
run_cmd do
  let h := (← getEnv).header
  let mut modules := 0
  let mut theorems := 0
  let mut hits := 0
  IO.println "module\tdeclaration\ttype refs\tbody refs"
  for name in h.moduleNames, data in h.moduleData do
    if !(`Rule30).isPrefixOf name then continue
    modules := modules + 1
    for c in data.constants do
      if c.isTheorem then theorems := theorems + 1
      let ty := refs c.type
      let body := (c.value?.map refs).getD ""
      if !ty.isEmpty || !body.isEmpty then
        hits := hits + 1
        IO.println s!"{name}\t{privateToUserName c.name}\t{ty}\t{body}"
  if hits == 0 then throwError "No references to the seed found"
  IO.eprintln s!"Reviewed {modules} modules with {theorems} theorems. {hits} declarations matched."
