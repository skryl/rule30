import Rule30.PentaTollEastStrikeGridFifoCadence
import Rule30.TrackChimeCycle

/-! Every odd number of slots changes the eight physical packet cells,
independently of both the eastern data and the state of the latch.
Thus the controller can also drive the unbounded moving clock. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
open Two.Feedback.Five (packet)
open TrackChime.Cycle (Active)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {x : Row} {p : Program} {n r : Nat}

theorem separated (a b : Bool) :
    ∃i : Fin 8, (packet (Bell.packet (before a))).testBit i.val ≠
      (packet (Bell.packet (after b))).testBit i.val := by
  exact ⟨if a then (if b then 5 else 6) else 3,by decide +revert +kernel⟩

theorem changes (h : initial p x) (k m : Nat) (s : k%2=0) (t : m%2=1) :
    ∃i : Int,0≤i ∧ i<8 ∧ run x (524288*k) i≠run x (524288*m) i := by
  obtain ⟨i,g⟩ := separated (seen p x (k/2)) (seen p x (m/2))
  refine ⟨↑i.val,by omega,by omega,?_⟩
  rw [Stem.sample (runs h k) _ i.isLt,Stem.sample (runs h m) _ i.isLt,
    state,state,if_pos s,if_neg (by omega)]
  exact g

theorem active (h : initial p x) (q : Controller.Repeats p n r) (s : r%2=1) :
    Active (run x (524288*n)) (524288*r) := by
  refine ⟨by omega,?_,?_⟩
  · intro i l
    rw [←run_add,←Nat.mul_add]
    have a := (runs h (n+r)).base i l
    rw [supply,controller.shared q] at a
    exact a.trans ((runs h n).base i l).symm
  intro k
  rw [←run_add,←run_add,Nat.mul_assoc,←Nat.mul_add,
    ←Nat.mul_add,←Nat.mul_add]
  by_cases l : (n+r*k)%2=0
  · obtain ⟨i,b,c,f⟩ := changes h (n+r*k) (n+(r*k+r)) l (by omega)
    exact ⟨i,b,by omega,f⟩
  obtain ⟨i,b,c,f⟩ := changes h (n+(r*k+r)) (n+r*k) (by omega) (by omega)
  exact ⟨i,b,by omega,f.symm⟩

theorem origin (q : Controller.Repeats p 0 r) (s : r%2=1) (u : List Bool) :
    Active ((install p 0 r).row u) (524288*r) := active (seed q u) q s

def gate (k : Nat) := if k%7=5 then Admission.allow else Admission.off

theorem fixed : Controller.Repeats gate 0 7 :=
  ⟨by decide,fun i _ => by rw [gate,gate,show (i+7)%7=i%7 by omega]⟩

theorem selected (h : initial gate x) (t : Nat) :
    (∃v,t≤v ∧ Plate.alarm.fires (run x v)) ↔
      ∃k,k%14=5 ∧ pickup x k=true := by
  rw [listener h]
  have f (i : Nat) : hit gate x i=true ↔ (2*i+1)%7=5 ∧ pickup x (2*i+1)=true := by
    rw [hit,gate]
    split <;> rename_i e <;> cases pickup x (2*i+1) <;>
      simp [e,Admission.apply,Admission.allow,Admission.off]
  simp only [f]
  constructor
  · rintro ⟨i,d,l⟩
    exact ⟨2*i+1,by omega,l⟩
  rintro ⟨k,d,l⟩
  exact ⟨k/2,by omega,by rwa [show 2*(k/2)+1=k by omega]⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence
