import Rule30.CompassDuetAlarm

/-!
One restartable event detector for both headers. The sequence
number and ordinary index are used only to state the invariant.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Ruler (frame)

def count (mode : Bool) (p : Program) (x i : Nat) :=
  if mode then 2*x+i else slot p (x+i)

def state (mode : Bool) (p : Program) (x i : Nat) := entry p (count mode p x i)

theorem base {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) (b : Bool) :
    state b p x 0=entry p (2*x) := by
  rw [state,count,Nat.add_zero,Nat.add_zero,(atZero h).1]
  simp

theorem rising (b : Bool) (p : Program) (x i : Nat) :
    state b p x i<state b p x (i+1) := by
  have g : count b p x i<count b p x (i+1) := by
    rw [count,count]
    split
    · omega
    rw [←Nat.add_assoc x]
    exact ahead p (x+i)
  have f := Radix.increasing (w:=2) (by decide) (1::p) (count b p x i)
    (count b p x (i+1)-count b p x i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt g)] at f
  unfold state entry;omega

theorem growth (b : Bool) (p : Program) (x i : Nat) :
    state b p x 0+i≤state b p x i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => have := rising b p x i;omega

namespace Panel
variable (q : Panel)

def returns (y : Row) : Nat → Nat → Prop
  | 0, t => t=0
  | i+1, t => ∃ r s, returns y i r ∧ q.event (frame y r) s=true ∧ t=r+s

def elapsed (p : Program) (x i : Nat) :=
  q.span (state q.mode p x 0) (state q.mode p x i)

theorem alarm (p : Program) (x i t : Nat) :
    q.event (q.row (state q.mode p x i)) t=
      decide (t=q.span (state q.mode p x i) (state q.mode p x (i+1))) := by
  cases u : q.mode
  · rw [state,state,count,count,if_neg (by decide),if_neg (by decide),←Nat.add_assoc x]
    exact q.directAlarm u p (x+i) t
  rw [state,state,count,count,if_pos rfl,if_pos rfl,←Nat.add_assoc (2*x)]
  exact q.ordinary p _ t (.inr u)

theorem reaches (p : Program) (x i : Nat) :
    i≤q.elapsed p x i ∧ Chime.phase (state q.mode p x 0)≤Chime.phase (state q.mode p x i) ∧
      frame (q.row (state q.mode p x 0)) (q.elapsed p x i)=q.row (state q.mode p x i) := by
  have h := growth q.mode p x i
  have b := Chime.monotone (show state q.mode p x 0≤state q.mode p x i by omega)
  have v := Nat.le_mul_of_pos_left
    (Chime.phase (state q.mode p x i)-Chime.phase (state q.mode p x 0)) (q.e.positive q.i)
  change _≤q.elapsed p x i at v
  exact ⟨by omega,by omega,q.continuous (by omega)⟩

theorem more (p : Program) (x i : Nat) :
    q.elapsed p x (i+1)=q.elapsed p x i+
      q.span (state q.mode p x i) (state q.mode p x (i+1)) := by
  have u := (q.reaches p x i).2.1
  have v := Chime.monotone (Nat.le_of_lt (rising q.mode p x i))
  rw [elapsed,elapsed,Radix.Panel.span,Radix.Panel.span,Radix.Panel.span,←Nat.mul_add]
  apply congrArg (fun d => q.P*d)
  omega

theorem exactReturns (p : Program) (x i t : Nat) :
    q.returns (q.row (state q.mode p x 0)) i t ↔ t=q.elapsed p x i := by
  induction i generalizing t with
  | zero => rw [returns,elapsed,Radix.Panel.span,Nat.sub_self,Nat.mul_zero]
  | succ i ih =>
    rw [returns,q.more]
    constructor
    · rintro ⟨r,s,u,v,e⟩
      have f := (ih r).mp u
      rw [f,(q.reaches p x i).2.2,q.alarm] at v
      rw [e,f,of_decide_eq_true v]
    intro e
    exact ⟨_,_,(ih _).mpr rfl,by rw [(q.reaches p x i).2.2,q.alarm,decide_eq_true rfl],e⟩

end Panel
end Rule30.Rotor.Front.Pair.Compass.Duet
