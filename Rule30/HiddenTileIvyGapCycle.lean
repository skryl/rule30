import Rule30.HiddenTileIvyGapVeto

/-! The one written at phase zero waits behind 2n+2 zeros.
A marked launch consumes it after precisely 2n+3 turns. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Twig (state)
open Willow (Slot older)

def current (n k : Nat) : Slot :=
  if phase n k=0 then 3 else if phase n k=last n then 2 else 1

variable {n k : Nat} {c b : Bool}

theorem fresh (n : Nat) (c b : Bool) : slot n c b 0=header b := rfl

theorem dark (n : Nat) (c : Bool) (k : Nat) : slot n c false (k+1)=0 := by
  induction k with
  | zero =>
    rw [slot.next,fresh,control,if_pos (start n),if_neg (by decide)]
  | succ k ih => rw [slot.next,ih,zero]

theorem forwardSlot (l : phase n k<last n) (c : Bool) :
    control n c k (current n k)=current n (k+1) := by
  rw [control,current,current,forward l]
  have u : 0<zeros n := by unfold zeros;omega
  by_cases e : phase n k=0
  · rw [if_pos e,if_pos e,if_pos rfl,if_neg (by omega),
      if_neg (by unfold last;omega)]
  rw [if_neg e,if_neg (show phase n k≠last n by omega),if_neg e,if_neg (show phase n k≠last n by omega),if_pos rfl,
    if_neg (show phase n k+1≠0 by omega)]
  by_cases a : phase n k=zeros n
  · rw [if_pos a,if_pos (by unfold last;omega)]
  rw [if_neg a,if_neg (by unfold last;omega)]

theorem returning (n k : Nat) : slot n true true k=current n k := by
  induction k with
  | zero => rw [current,if_pos (start n)];rfl
  | succ k ih =>
    rw [slot.next,ih]
    have e := bound n k
    by_cases a : phase n k=last n
    · have l : phase n k≠0 := by unfold last at a;omega
      rw [control,current,current,if_neg l,if_pos a,if_neg l,if_pos a,if_pos (wrap a)]
      rfl
    exact forwardSlot (by omega) _

theorem finished (n k : Nat) :
    slot n false true k=if k<span n then current n k else 0 := by
  induction k with
  | zero =>
    rw [if_pos (by unfold span;omega),current,if_pos (start n)];rfl
  | succ k ih =>
    rw [slot.next,ih]
    by_cases a : k<span n
    · rw [if_pos a]
      have e : phase n k=k := Nat.mod_eq_of_lt a
      by_cases w : k+1<span n
      · rw [if_pos w,forwardSlot (by unfold span at *;omega)]
      have z : phase n k=last n := by unfold span at *;omega
      have l : phase n k≠0 := by unfold last at z;omega
      rw [if_neg w,control,current,if_neg l,if_pos z,if_neg l,if_pos z]
      rfl
    rw [if_neg a,zero,if_neg (by omega)]

theorem current.mark (n k : Nat) : current n k=2 ↔ phase n k=last n := by
  rw [current]
  split
  · exact iff_of_false (by decide) (by unfold last;omega)
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by decide) (by assumption)

theorem every (n : Nat) (c b : Bool) (k : Nat) :
    marked n c b k ↔ b=true ∧ phase n k=last n ∧ (c=true ∨ k=last n) := by
  rw [marked.exact]
  cases b with
  | false =>
    cases k with
    | zero => rw [fresh];simp [show header false≠2 by decide]
    | succ k => rw [dark];simp [show (0:Slot)≠2 by decide]
  | true =>
    cases c with
    | true => simp [returning,current.mark]
    | false =>
      rw [finished]
      by_cases a : k<span n
      · have e : phase n k=k := Nat.mod_eq_of_lt a
        rw [if_pos a,current.mark,e]
        simp
      rw [if_neg a]
      simp [show (0:Slot)≠2 by decide,show k≠last n by unfold span at a;omega]

end Rule30.HiddenTile.Ivy.Gap
