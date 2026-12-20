import Rule30.LampStopCarrier29RearmBoard

/-! The physical nonzero flag inside an add controls the following zero test and the entire subsequent program. -/
namespace Rule30.LampStop.Carrier29.Rearm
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

open Three (western)
variable {x : Row} {n k : Nat} {s : Tape} {b d : Bool}

theorem Machine.flag (h : Machine x n k ((Op.add b).slot s)) :
    frame x 156 (-↑(n+230:Nat))=decide (0<k+b.toNat) := by
  have a := h.live
  rw [←Nat.zero_add (29*k)] at a
  have u := Fan.written h.space h.add a
  rw [Nat.zero_add] at u
  rw [u]
  cases b <;> simp

theorem Machine.rewrite (h : Machine x n k ((Op.add b).slot ((Op.reset d).slot s))) :
    Machine (frame x (488+cost d)) (n+715+width d)
      (value d (frame x 156 (-↑(n+230:Nat)))).toNat s := by
  rw [h.flag,Ruler.add]
  exact h.step.step

theorem Machine.probe (h : Machine x n k ((Op.add b).slot ((Op.reset d).slot
      ((Op.read f).slot s)))) (op : Fan.Op) :
    frame x (488+cost d+Fan.age op) (Fan.site (n+715+width d) op)=
      Fan.gate op (!(value d (frame x 156 (-↑(n+230:Nat))))) f := by
  have a := h.rewrite.peek 0 (Nat.zero_le _) op
  rw [show (29:Nat)*0=0 by decide, Nat.zero_add] at a
  rw [Ruler.add,a]
  cases value d (frame x 156 (-↑(n+230:Nat))) <;> rfl

theorem same_payload (h : Machine x n 0 ((Op.add false).slot s)) :
    West (frame (Edit.raised x n) 332) (n+715)=s := by
  have hn := h.space
  have z : Shows x n pulse := by simpa only [show 29*0=0 by rfl,Ruler.origin] using h.live.active
  have f : Arrival x (n+715) 5 488 := h.live.next hn h.add
  have p : ∀r<361,trit (Edit.raised x n) (n+715) r=clock (5+156+r) :=
    (Edit.timed (Edit.late_signal hn z h.add)).1
  have lead : Shows (frame x 156) (n+715) (carrier 161 332) := by
    intro r l
    simp [carrier] at l ⊢
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (f.prior _ (by omega)).trans (clock_congr (by omega))
  have change : Shows (Edit.raised x n) (n+715) (carrier 161 332) := by
    intro r l
    simp [carrier] at l ⊢
    exact p _ (by omega)
  have eq : West (Edit.raised x n) (n+715)=West (frame x 156) (n+715) := by
    funext j
    rw [West,drop,western,Edit.raised,Quad.Pulse.Beat.Toggle.Meet.force,if_neg (by omega)]
    rfl
  have v := move (by omega) lead
  have w := move (by omega) change
  rw [show (carrier 161 332).length=332 by simp [carrier],←Ruler.add] at v
  rw [show (carrier 161 332).length=332 by simp [carrier],eq,←v] at w
  exact w.trans h.step.west

theorem Machine.changed (h : Machine x n 0 ((Op.add false).slot s)) :
    Machine (frame (Edit.raised x n) 332) (n+715) 1 s := by
  have hn := h.space
  have z : Shows x n pulse := by simpa only [show 29*0=0 by rfl,Ruler.origin] using h.live.active
  obtain ⟨a,c⟩ := Edit.timed (Edit.late_signal hn z h.add)
  have f : Arrival (Edit.raised x n) (n+715) 161 (332+29*1) := ⟨by decide,a,c⟩
  exact ⟨by omega,ready f,same_payload h⟩

theorem intervention (h : Machine x n 0 ((Op.add false).slot ((Op.reset d).slot s))) :
    frame x 156 (-↑(n+230:Nat))=false ∧
    (∀j,Edit.raised x n j=(if j= -↑(n+230:Nat) then true else frame x 156 j)) ∧
    Machine (frame x (488+cost d)) (n+715+width d) d.toNat s ∧
    Machine (frame (Edit.raised x n) (332+cost d)) (n+715+width d) (!d).toNat s := by
  have f : frame x 156 (-↑(n+230:Nat))=false := h.flag
  refine ⟨f,fun _ => rfl,?_,?_⟩
  · have a := h.rewrite
    rw [f,value,Bool.xor_false] at a
    exact a
  rw [Ruler.add]
  have v := h.changed.step
  rw [show (Op.reset d).act 1=(!d).toNat by cases d <;> rfl] at v
  exact v

end Rule30.LampStop.Carrier29.Rearm
