import Rule30.CompassSweepValley

/-!
The same detector restarts after each accepted event. The global
clock below is for verification alone. Its prediction agrees with
every event count on every compiled row.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Ruler (frame)
variable (q : Panel)

def returns (x : Row) : Nat → Nat → Prop
  | 0, t => t=0
  | m+1, t => ∃ u v, returns x m u ∧ q.event (frame x u) v=true ∧ t=u+v

def elapsed (n m : Nat) := q.P*(Chime.phase (label n m)-Chime.phase n)

theorem reaches (n m : Nat) :
    m≤q.elapsed n m ∧ Chime.phase n≤Chime.phase (label n m) ∧
      frame (q.row n) (q.elapsed n m)=q.row (label n m) := by
  have h := increase n m
  have a := Chime.monotone (show n≤label n m by omega)
  have v := Nat.le_mul_of_pos_left (Chime.phase (label n m)-Chime.phase n) (q.e.positive q.i)
  change _≤q.elapsed n m at v
  exact ⟨by omega,by omega,q.continuous (by omega)⟩

theorem more (n m : Nat) :
    q.elapsed n (m+1)=q.elapsed n m+q.time (label n m) := by
  have u := (q.reaches n m).2.1
  have a := future (label n m)
  rw [elapsed,elapsed,succ,time,←Nat.mul_add]
  apply congrArg (fun d => q.P*d)
  omega

theorem timed {n m : Nat} {x : Row}
    (h : ∀ i<m, ∀ t, q.event (frame x (q.elapsed n i)) t=decide (t=q.time (label n i))) :
    ∀ t, q.returns x m t ↔ t=q.elapsed n m := by
  induction m with
  | zero => intro t;rw [returns,elapsed,base,Nat.sub_self,Nat.mul_zero]
  | succ m ih =>
    have p := ih (fun i hi => h i (by omega))
    intro t
    rw [returns,q.more]
    constructor
    · rintro ⟨u,v,a,b,c⟩
      have f := (p u).mp a
      rw [f,h m (by omega)] at b
      exact c.trans (by rw [f,of_decide_eq_true b])
    intro a
    exact ⟨_,_,(p _).mpr rfl,by rw [h m (by omega),decide_eq_true rfl],a⟩

theorem exactReturns (n m t : Nat) :
    q.returns (q.row n) m t ↔ t=q.elapsed n m := by
  apply q.timed _ t
  intro i _ s
  rw [(q.reaches n i).2.2,q.alarm]

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
