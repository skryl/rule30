import Rule30.CompassRadixBoundary

/-!
The event from the moving trace restarts on each accepted row.
The elapsed-time formula is only a prediction. The measurements
themselves have no counter, digit maxima or sequence of dates.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix.Panel
open Ruler (frame)
variable (q : Panel)

def returns (w : Nat) (x : Row) : Nat → Nat → Prop
  | 0, t => t=0
  | i+1, t => ∃ r s, returns w x i r ∧ q.event w (frame x r) s=true ∧ t=r+s

def elapsed (w : Nat) (p : Program) (c i : Nat) := q.span (rank w p c) (rank w p (c+i))

theorem reaches {w : Nat} (a : 0<w) (p : Program) (c i : Nat) :
    i≤q.elapsed w p c i ∧ Chime.phase (rank w p c)≤Chime.phase (rank w p (c+i)) ∧
      frame (q.row (rank w p c)) (q.elapsed w p c i)=q.row (rank w p (c+i)) := by
  have h := increasing a p c i
  have b := Chime.monotone (show rank w p c≤rank w p (c+i) by omega)
  have v := Nat.le_mul_of_pos_left
    (Chime.phase (rank w p (c+i))-Chime.phase (rank w p c)) (q.e.positive q.i)
  change _≤q.elapsed w p c i at v
  exact ⟨by omega,by omega,q.continuous (by omega)⟩

theorem more {w : Nat} (a : 0<w) (p : Program) (c i : Nat) :
    q.elapsed w p c (i+1)=q.elapsed w p c i+q.span (rank w p (c+i)) (rank w p (c+i+1)) := by
  have u := (q.reaches a p c i).2.1
  have v := future (step a p (c+i))
  rw [elapsed,elapsed,←Nat.add_assoc c,span,span,span,←Nat.mul_add]
  apply congrArg (fun d => q.P*d)
  omega

theorem exactReturns {w : Nat} (a : 0<w) (p : Program) (c i t : Nat) :
    q.returns w (q.row (rank w p c)) i t ↔ t=q.elapsed w p c i := by
  induction i generalizing t with
  | zero => rw [returns,elapsed,span,Nat.add_zero,Nat.sub_self,Nat.mul_zero]
  | succ i ih =>
    rw [returns,q.more a]
    constructor
    · rintro ⟨r,s,u,v,e⟩
      have f := (ih r).mp u
      rw [f,(q.reaches a p c i).2.2,q.alarm (step a p (c+i))] at v
      rw [e,f,of_decide_eq_true v]
    intro e
    exact ⟨_,_,(ih _).mpr rfl,by rw [(q.reaches a p c i).2.2,
      q.alarm (step a p (c+i)),decide_eq_true rfl],e⟩

end Rule30.Rotor.Front.Pair.Compass.Radix.Panel
