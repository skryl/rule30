import Rule30.MovingReelSpindle

/-!
A pair of alternatives with up to two letters each, at each of two
broadcast values. The same four-slot pattern is used everywhere.
-/
namespace Rule30.MovingReel.Spindle
open Spool (Frames)
open DoubleRelay.Bobbin.Track.Twin (odd)

variable {α : Type}

def quad (f : Bool → Bool → Option α) : Frames α :=
  [f false false,f true true,f true false,f false true]

def lanes (f : Bool → Bool → List α) : Frames α :=
  quad (fun p b=>(f p b)[0]?)++quad (fun p b=>(f p b)[1]?)

def shift (b : Bool) : Frames α := if b then [none,none] else []

theorem slot (f : Bool → Bool → Option α) (p b : Bool) (r : Frames α) :
    select p b (quad f++r)=(f p b).toList++select p b r := by
  cases p <;> cases b <;> simp [quad,select]

theorem word (f : Bool → Bool → List α) (p b : Bool) (r : Frames α)
    (l : (f p b).length≤2) :
    select p b (lanes f++r)=f p b++select p b r := by
  rw [lanes,List.append_assoc,slot,slot,←List.append_assoc]
  generalize f p b=u at l ⊢
  match u with
  | [] | [_] | [_,_] => rfl
  | _::_::_::_ => simp at l

theorem toggle (p b d : Bool) (r : Frames α) :
    select p b (shift d++r)=select (p ^^ d) b r := by
  cases p <;> cases b <;> cases d <;> rfl

theorem four (n : Nat) (w : Frames α) :
    select false false (List.replicate n none++w)=
      select false false (List.replicate (n%4) none++w) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases d : n<4
    · rw [Nat.mod_eq_of_lt d]
    have h := ih (n-4) (by omega)
    rw [show (n-4)%4=n%4 by omega] at h
    conv => lhs; rw [show n=n-4+4 by omega]
    exact h

theorem square (n : Nat) (w : Frames α) :
    select false false (List.replicate (n*n) none++w)=select false (odd n) w := by
  rw [four]
  have sq : (n*n)%4 = if odd n then 1 else 0 := by
    rw [Nat.mul_mod]
    rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h
    all_goals rw [h];simp [odd];split <;> omega
  rw [sq]
  cases odd n <;> rfl

end Rule30.MovingReel.Spindle
