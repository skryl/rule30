import Rule30.CompassChimeEarlier

/-!
Return dates from local observations only. The recurrence starts at
the initial row and restarts the same detector after every success.
The label and the elapsed function are for verification.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Ruler (frame)

def label (n m : Nat) := iterateSource Turn.step n m

theorem zero (n : Nat) : label n 0=n := rfl

theorem succ (n m : Nat) : label n (m+1)=Turn.step (label n m) :=
  Turn.combine n m 1

theorem higher (n : Nat) {i m : Nat} (h : i<m) : label n i<label n m := by
  have e := Turn.combine n i (m-i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt h)] at e
  rw [label,label,e]
  have := Turn.increase (iterateSource Turn.step n i) (m-i)
  omega

namespace Panel
variable (q : Panel)

def returns (x : Row) : Nat → Nat → Prop
  | 0, t => t=0
  | m+1, t => ∃ u v, returns x m u ∧ q.event (frame x u) v=true ∧ t=u+v

def elapsed (n m : Nat) := q.P*(phase (label n m)-phase n)

theorem reaches (n m : Nat) :
    m≤q.elapsed n m ∧ phase n≤phase (label n m) ∧
      frame (q.row n) (q.elapsed n m)=q.row (label n m) := by
  have h : n+m≤label n m := Turn.increase _ _
  have a := monotone (show n≤label n m by omega)
  have v := Nat.le_mul_of_pos_left (phase (label n m)-phase n) (q.e.positive q.i)
  change _≤q.elapsed n m at v
  exact ⟨by omega,by omega,q.continuous (by omega)⟩

theorem plus (n m : Nat) :
    q.elapsed n (m+1)=q.elapsed n m+q.ticks (label n m) := by
  have u := (q.reaches n m).2.1
  rw [elapsed,elapsed,succ,advance,ticks,←Nat.mul_add]
  apply congrArg (fun d => q.P*d)
  omega

theorem extend {x : Row} {m s v : Nat}
    (p : ∀ t, q.returns x m t ↔ t=s)
    (h : ∀ t, q.event (frame x s) t=decide (t=v)) (t : Nat) :
    q.returns x (m+1) t ↔ t=s+v := by
  rw [returns]
  constructor
  · rintro ⟨u,w,a,b,c⟩
    have f := (p u).mp a
    rw [f,h] at b
    exact c.trans (by rw [f,of_decide_eq_true b])
  intro a
  exact ⟨s,v,(p _).mpr rfl,by rw [h];simp,a⟩

theorem timed {n m : Nat} {x : Row}
    (h : ∀ i<m, ∀ t, q.event (frame x (q.elapsed n i)) t=decide (t=q.ticks (label n i))) :
    ∀ t, q.returns x m t ↔ t=q.elapsed n m := by
  induction m with
  | zero => intro t;rw [returns,elapsed,zero,Nat.sub_self,Nat.mul_zero]
  | succ m ih =>
    intro t
    rw [q.plus]
    exact q.extend (ih (fun i hi => h i (by omega))) (h m (by omega)) t

theorem exactReturns (n m t : Nat) :
    q.returns (q.row n) m t ↔ t=q.elapsed n m := by
  apply q.timed _ t
  intro i _ s
  rw [(q.reaches n i).2.2,q.alarm]

end Panel
end Rule30.Rotor.Front.Pair.Compass.Chime
