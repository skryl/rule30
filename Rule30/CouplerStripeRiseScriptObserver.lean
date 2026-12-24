import Rule30.CouplerStripeRiseScriptBlock

/-! There is only one observation path. A report on that path
identifies the deepest marker even for a row with no given code.
The observer never receives a program length or a list of dates. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

inductive Follow (x : Row) : Nat → Nat → Prop
  | start : Follow x 0 1
  | step {m s : Nat} {b : Bool} (h : Follow x m s) (d : Turn x m s b) :
      Follow x (m+1) (jump m s b)

def Alert (x : Row) (m : Nat) := ∃s,Follow x m s ∧ Seen x m s .eq

variable {x : Row} {a m n s t : Nat} {b : Bool} {i j : Int}

theorem Follow.pos (d : Follow x m s) : 0<s := by
  cases d with
  | start => decide
  | step _ _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (grows ..)

theorem Follow.unique (d : Follow x m s) (e : Follow x m t) : s=t := by
  induction d generalizing t with
  | start => cases e;rfl
  | step _ u ih =>
    cases e with
    | step v w =>
      obtain rfl := ih v
      rw [u.unique w]

theorem Program.reached (bs : List Bool) (r : Program x m s bs t) (f : Follow x m s) :
    Follow x (m+3*bs.length) t := by
  induction bs generalizing s m with
  | nil =>
    change s=t at r
    simpa [r] using f
  | cons b bs ih =>
    obtain ⟨g,h⟩ := r
    rw [List.length_cons,show m+3*(bs.length+1)=m+3+3*bs.length by omega]
    exact ih h (.step (.step (.step f g.issue.verdict) g.second) g.third)

theorem follows (p : Pivot.Enabled x) (l : 0<s) (r : Turn x m s b)
    (v : Visit x (tick (jump m s b)) i) : Ready x (m+1) (jump m s b) i := by
  obtain ⟨k,a,h,_,z⟩ := r
  have q := h.valid p l
  have d : 0<skip m s := by have := (beat m s).later;omega
  obtain ⟨j,y⟩ := visit p d
  have w := correct p (k:=k) d (by have := q.1;omega) y a
  apply proceed p q.2 y (beat m s) v
  rw [timetable]
  cases b with
  | true => exact Or.inl ⟨w.2.2.mp z,retain ..⟩
  | false => exact Or.inr ⟨w.1.mp z,replace m s 9 9⟩

theorem Follow.invariant (d : Follow x m s) (p : Pivot.Enabled x)
    (v : Visit x (tick s) i) : Ready x m s i := by
  cases d with
  | start => exact ⟨by decide,v,fun _ _ h _ => by omega⟩
  | step g h => exact follows p g.pos h v

theorem Alert.result (d : Alert x m) (p : Pivot.Enabled x) :
    ∃i,Last x i ∧ Threshold i m := by
  obtain ⟨s,f,k,a,h,_,z⟩ := d
  have q := h.valid p f.pos
  have l : 0<skip m s := by have := (beat m s).later;omega
  obtain ⟨j,y⟩ := visit p l
  have g := (correct p (k:=k) l (by have := q.1;omega) y a).2.1.mp z
  subst j
  exact ⟨_,finish p (f.invariant p q.2) y (beat ..)⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
