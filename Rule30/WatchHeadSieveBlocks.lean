import Rule30.WatchHeadSieveTransmit

/-! Unmarked commands with real appendants. Each triple 100 or 001
emits exactly one symbol at the old end. It leaves phase zero ready.
The inverse operation on a nonempty queue gives inputs of every odd
length with an unbounded number of such transitions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Pulse (Word)
open CTS (Program Config)

def prog : Program := ⟨3,by decide,fun i => [decide (i.val=0)]⟩
def goal : Plan.Target where
  prog := prog
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by intro i;exact (show 1≤2 by decide)

def group (b : Bool) : Word := [b,false,!b]
def earlier (w : Word) := group (w.getLastD false) ++ w.dropLast
def tape : Nat → Bool → Word
  | 0,b => [b]
  | n+1,b => earlier (tape n b)

theorem length (n : Nat) (b : Bool) : (tape n b).length=2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tape,earlier,group,ih]; omega

theorem nonempty (n : Nat) (b : Bool) : tape n b≠[] := by
  intro h
  have e := length n b
  rw [h,List.length_nil] at e
  omega

theorem stepThree (b : Bool) (u : Word) :
    iterateSource CTS.next (CTS.initial prog (group b++u)) 3=CTS.initial prog (u++[b]) := by
  cases b <;> simp [iterateSource,CTS.initial,CTS.next,prog,group]

theorem restored (n : Nat) (b : Bool) :
    iterateSource CTS.next (CTS.initial prog (tape (n+1) b)) 3=CTS.initial prog (tape n b) := by
  rw [tape,earlier,stepThree,List.getLastD_eq_getLast?,List.getLast?_eq_getLast (nonempty n b),
    Option.getD_some,List.dropLast_concat_getLast]

theorem quiet (b : Bool) (u : Word) (i : Nat) (h : i<3) :
    ¬goal.marked (iterateSource CTS.next (CTS.initial prog (group b++u)) i) := by
  intro m
  match i with
  | 0 => exact (by decide : (0:Nat)≠1) (congrArg Fin.val m.1)
  | 1 => cases b <;> exact (by decide : some false≠some true) m.2
  | 2 => cases b <;> exact (by decide : (2:Nat)≠1) (congrArg Fin.val m.1)
  | _+3 => omega

/-- At command boundaries the remaining count and one wire identify
the entire source state, including the surviving queue. -/
def state (k : Nat) (b : Bool) :=
  match k%3 with
  | 0 => CTS.initial prog (tape (k/3) b)
  | 1 => iterateSource CTS.next (CTS.initial prog (tape (k/3+1) b)) 2
  | _ => CTS.next (CTS.initial prog (tape (k/3+1) b))

theorem ready (n : Nat) (b : Bool) : state (3*n) b=CTS.initial prog (tape n b) := by
  rw [state,show 3*n%3=0 by omega,show 3*n/3=n by omega]

theorem moves (k : Nat) (b : Bool) :
    ¬goal.marked (state (k+1) b) ∧ CTS.next (state (k+1) b)=state k b := by
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with e|e|e
  · simp only [state,e,show (k+1)%3=1 by omega,show (k+1)/3=k/3 by omega]
    exact ⟨quiet _ _ 2 (by decide),restored _ _⟩
  · simp only [state,e,show (k+1)%3=2 by omega,show (k+1)/3=k/3 by omega]
    exact ⟨quiet _ _ 1 (by decide),rfl⟩
  simp only [state,e,show (k+1)%3=0 by omega,show (k+1)/3=k/3+1 by omega]
  exact ⟨quiet _ _ 0 (by decide),True.intro⟩

private theorem nextAt (k : Nat) (s : Config prog) :
      iterateSource CTS.next s (k+1)=CTS.next (iterateSource CTS.next s k) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => exact ih _

theorem prefixRun (n : Nat) (b : Bool) (j : Nat) (h : j≤3*n) :
    iterateSource CTS.next (CTS.initial prog (tape n b)) j=state (3*n-j) b := by
  induction j with
  | zero => exact (ready n b).symm
  | succ j ih =>
    rw [nextAt,ih (by omega),show 3*n-j=3*n-(j+1)+1 by omega,(moves _ _).2]

theorem noEarly (n : Nat) (b : Bool) (j : Nat) (h : j≤3*n) :
    ¬goal.marked (iterateSource CTS.next (CTS.initial prog (tape n b)) j) := by
  rw [prefixRun _ _ _ h]
  cases 3*n-j with
  | zero => exact fun m => (by decide : (0:Nat)≠1) (congrArg Fin.val m.1)
  | succ k => exact (moves _ _).1

theorem made (n : Nat) :
    goal.marked (iterateSource CTS.next (CTS.initial prog (tape n true)) (3*n+1)) := by
  rw [nextAt,prefixRun n _ _ (by omega),Nat.sub_self]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
