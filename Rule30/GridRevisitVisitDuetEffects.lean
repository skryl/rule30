import Rule30.GridRevisitVisitDuetState

/-!
The two operations are checked independently on an arbitrary valid
register. In particular the second accepts either target value,
including a replacement at the first write.
-/
namespace Rule30.Grid.Revisit.Visit.Duet
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {s : Tape} {u : Program}
open Logic (Six chunk)

def opening (b : Bool) := act (count b) (lead b)
def closing (u : Program) := act 0 (later u)

theorem firstGate (h : Stores s (phase 0 a) true) (b : Bool) :
    Effect s (opening b s) a (first b) := by
  have c : ∀b : Bool, Check (count b) (lead b) (first b) := by
    unfold Check
    decide +kernel
  exact effect h (c b)

theorem retained (h : Stores s (phase 0 a) true) (b : Bool) :
    Stores (opening b s) (phase 0 a) true := by
  exact fun k l => ((firstGate h b).1 k l).trans (h k l)

theorem secondGate (h : Stores s (phase 0 a) true) (u : Program) :
    Effect s (closing u s) a (second (index u)) := by
  have c : ∀v : Program, Check 0 (later v) (second (index v)) := by
    unfold Check
    decide +kernel
  exact effect h (c u)

theorem pair (h : Stores s (phase 0 a) true) (b : Bool) (v : Selector) :
    let p := choose b v
    let z := opening b s
    Effect s z a (first b) ∧ Effect z (closing p z) a (second v) := by
  have e := secondGate (retained h b) (choose b v)
  rw [(choices b v).2] at e
  exact ⟨firstGate h b,e⟩

end Rule30.Grid.Revisit.Visit.Duet
