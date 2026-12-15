import Rule30.DoubleRelayRulerMask

/-!
Factor the input commands into matching units, one first mismatch,
a run of constant length markers and a prefix of a single automatic
word, consumed in reverse. Only the lengths and comparison side vary.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up parity upper span)
open RelayTrack (words second)
open Recurrent Recurrent.Line Routing.Op
open Feedback.Pad (Letters)

def invert : Instruction := (true,false)

def both : Nat → Letters
  | 0 => []
  | n+1 => invert::Choice.keep::both n

def plain : Nat → Letters
  | 0 => []
  | n+1 => invert::invert::plain n

def master : Nat → Letters
  | 0 => []
  | n+1 => invert::(if mark (n+1) then Choice.keep else invert)::master n

theorem common (h p : Nat) (l : h≤2*p) :
    words mask h (.send h p)=master h := by
  induction h generalizing p with
  | zero => rfl
  | succ h ih =>
    rw [words,Ferry.Job.next,Nat.add_sub_cancel,ih _ (by omega),master,second,mask,if_pos l]
    cases mark (h+1) <;> rfl

theorem clear (d r : Nat) (l : r≤d) :
    words mask (2*d+r) (.send (2*d+r) (d-r))=plain r ++ master (2*d) := by
  induction r with
  | zero =>
    rw [Nat.add_zero,Nat.sub_zero,common _ _ (by omega),plain,List.nil_append]
  | succ r ih =>
    rw [Nat.add_succ,words,Ferry.Job.next,show (2*d+r).succ-1=2*d+r by omega,
      show d-(r+1)+1=d-r by omega,ih (by omega),plain,second,mask]
    rw [if_neg (show ¬(2*d+r).succ≤2*(d-(r+1)) by omega)]
    rfl

def remainder (d : Nat) (v : Bool) : Letters :=
  if d=0 then [] else (v,v)::Choice.keep::(plain (d-1) ++ master (2*d))

theorem layout (x y : Nat) :
    RelayTrack.letters mask (up x y) (up y x)=
      both (min x y) ++ remainder (gap x y) (decide (y<x)) := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ y =>
      have p := clear (y+1) y (by omega)
      rw [show y+1-y=1 by omega] at p
      rw [RelayTrack.letters,show up 0 (y+1)=0 by simp [up],
        show up (y+1) 0=2*(y+1)+y+1 by unfold up;omega,
        Nat.max_eq_right (by omega),words,Ferry.Job.next,Nat.add_sub_cancel,p,
        show gap 0 (y+1)=y+1 by unfold gap;omega,remainder,if_neg (by omega)]
      rfl
  | succ x ih =>
    cases y with
    | zero =>
      have p := clear (x+1) x (by omega)
      rw [show x+1-x=1 by omega] at p
      rw [RelayTrack.letters,show up 0 (x+1)=0 by simp [up],
        show up (x+1) 0=2*(x+1)+x+1 by unfold up;omega,
        Nat.max_eq_left (by omega),words,Ferry.Job.next,Nat.add_sub_cancel,p,
        show gap (x+1) 0=x+1 by unfold gap;omega,remainder,if_neg (by omega)]
      rw [Nat.min_zero,decide_eq_true (by omega)]
      rfl
      omega
    | succ y =>
      have a (i j : Nat) : up (i+1) (j+1)=up i j+1 := by unfold up;omega
      rw [RelayTrack.letters,a,a,show max (up x y+1) (up y x+1)=max (up x y) (up y x)+1 by omega,
        words,Ferry.Job.next,← RelayTrack.letters,ih,
        show gap (x+1) (y+1)=gap x y by unfold gap;omega,
        show min (x+1) (y+1)=min x y+1 by omega,both]
      simp only [List.cons_append,Nat.succ_lt_succ_iff]
      rfl

theorem nesting (h k : Nat) (l : h≤k) : ∃ xs, master k=xs ++ master h := by
  induction k with
  | zero => exact ⟨[],by rw [show h=0 by omega,List.nil_append]⟩
  | succ k ih =>
    by_cases b : h=k+1
    · exact ⟨[],by rw [b,List.nil_append]⟩
    obtain ⟨xs,q⟩ := ih (by omega)
    rw [master,q]
    exact ⟨_::_::xs,rfl⟩

end Rule30.Two.RelayRuler
