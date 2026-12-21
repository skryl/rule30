import Rule30.LampStopCarrier29RimQuarterDuetBridgeFanStock

/-! A stationary receiver on sites −480 through −469.
The schedule in this file describes observations only. The receiver
tests its word on each individual row without using a clock. The
quiet orbit avoids it at all times. On an active orbit the addressed
cell reaches the receiver with its own gate value. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile

def fires (x : Row) := ∀i : Nat,i<12 → x (-469-↑i)=Mark.symbol.testBit i
def date (j : Nat) := 1025+3741*j

def address (v : Cells) : Nat → Nat
  | 0 => 0
  | j+1 => address v j+(38-(v j).toNat)

variable {x : Row} {v : Cells} {j k : Nat}

theorem balance (v : Cells) (j : Nat) : address v j+lag v j=129*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [address,lag,cost,Nat.mul_succ]
    cases v j <;> simp <;> omega

theorem ordered (v : Cells) (h : j<k) : address v j<address v k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have d : address v k<address v (k+1) := by
      rw [address]
      cases v k <;> simp <;> omega
    by_cases e : j=k
    · exact e.symm ▸ d
    exact Nat.lt_trans (ih (by omega)) d

theorem located (x : Row) (t : Nat) :
    fires (run x t) ↔ Mark.present (frame x t) (t+469) := by
  unfold fires Mark.present
  simp only [Ruler.frame,show ∀i : Nat, -↑(t+469+i:Nat)+(↑t:Int)= -469-↑i by intro;omega]

theorem raw {x : Row} (g : fires x) : x (-469)=true := by
  have z := g 0 (by decide)
  rw [Int.natCast_zero,Int.sub_zero] at z
  exact z

theorem Fresh.noAlarm (s : Fresh x 2 v) (q : Quiet x 2 23) (t : Nat) :
    ¬fires (run x t) := by
  rw [located]
  exact s.absent q _ _ (by omega)

theorem Fresh.gate (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*k))
    (l : address v j≤k) :
    run x (date j) (-469)=(decide (address v j=k) && v j) := by
  have z := balance v j
  have h := (s.live (by decide) a j).output (129*j) (by omega)
  rw [←Ruler.add,Ruler.frame,
    show 6+(1019+29*(129*j))=date j by unfold date;omega,
    show -↑(2+3741*j+1492:Nat)+(↑(date j):Int)= -469 by unfold date;omega,
    show decide (129*j=k+lag v j)=decide (address v j=k) by rw [decide_eq_decide];omega] at h
  exact h

theorem Fresh.low (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v k)) (l : j<k) :
    run x (date j) (-469)=false ∧ ¬fires (run x (date j)) := by
  have e := ordered v l
  have h := s.gate a (Nat.le_of_lt e)
  rw [decide_eq_false (by omega : address v j≠address v k),Bool.false_and] at h
  exact ⟨h,fun q => by have f := raw q;rw [h] at f;contradiction⟩

theorem Fresh.select (s : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) :
    run x (date j) (-469)=v j ∧ (fires (run x (date j)) ↔ v j=true) := by
  have h := s.gate a (Nat.le_refl (address v j))
  rw [decide_eq_true rfl,Bool.true_and] at h
  refine ⟨h,fun f => h.symm.trans (raw f),?_⟩
  intro e
  have g := s.live (by decide) a j
  rw [e] at g
  have f := Mark.hit g
  rw [←Ruler.add,balance,show 6+(1019+29*(129*j))=date j by unfold date;omega,
      show 2+3741*j+1492=date j+469 by unfold date;omega] at f
  exact (located _ _).mpr f

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Tile
end Rule30.LampStop.Carrier29.Rim
