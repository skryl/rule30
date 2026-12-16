import Rule30.CopperGuardTimerMove

/-!
A deterministic schedule on the physical mounted stream.
At each genuine rank it agrees with the entire old Move
relation, without querying that relation at run time.
-/
namespace Rule30.Copper.GuardTimer
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open GuardSentinel (socket input film real)
open GuardBeacon (Visit)

variable (p : Program) (w : Word)

def jump := command (GuardBeacon.board p w) (Queue.Fast.shape (socket p w).prog) (film p w)

def appointment : Nat → Option Nat
  | 0 => some (GuardBeacon.start p w)
  | k+1 => (appointment k).bind fun n => (jump p w k n).map (n+·)

def bit (k n : Nat) := head (GuardBeacon.board p w) (film p w) k n
def high (k : Nat) := ∃ n,appointment p w k=some n ∧ bit p w k n=true
def pair := ∃ k,high p w k ∧ high p w (k+12)
def out := ∃ k n,appointment p w k=some n ∧ jump p w k n=none

theorem actual : film p w=(GuardBeacon.board p w).row := funext (real p w)

theorem next {k n : Nat} (h : Visit p w k n) (d : Nat) :
    jump p w k n=some d ↔ GuardBeacon.edge p w n d := by
  obtain ⟨l,rfl⟩ := GuardBeacon.authentic p w h
  have r := (Queue.Binary.reaches (c:=GuardBeacon.board p w) rfl l).2.2
  rw [jump,GuardBeacon.edge,actual]
  exact valid _ ((socket p w).loaded _) r d

theorem contact (k n : Nat) : appointment p w k=some n ↔ Visit p w k n := by
  induction k generalizing n with
  | zero =>
    rw [appointment]
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact .start
    intro h
    cases h
    rfl
  | succ k ih =>
    rw [appointment]
    constructor
    · cases a : appointment p w k with
      | none => simp
      | some u =>
        have g := (ih _).mp a
        cases e : jump p w k u with
        | none => simp [e]
        | some d =>
          simp [e]
          rintro rfl
          exact .step g ((next p w g d).mp e)
    intro h
    cases h with
    | @step _ u d g e =>
      rw [(ih _).mpr g]
      simp [(next p w g d).mpr e]

theorem onlineVisit {k n d : Nat} (h : appointment p w k=some n) (e : jump p w k n=some d) :
    n<n+Queue.Binary.pop k (bit p w k n) ∧ n+Queue.Binary.pop k (bit p w k n)≤n+d ∧
      appointment p w (k+1)=some (n+d) := by
  have a := online (GuardBeacon.board p w) _ _ _ _ _ e
  exact ⟨a.1,a.2,by simp [appointment,h,e]⟩

theorem terminalVisit {k n : Nat} (h : appointment p w k=some n) :
    jump p w k n=none ↔
    CTS.halted (Queue.Flare.Focus.Path.state (socket p w).prog (input p w) k) := by
  obtain ⟨_,rfl⟩ := GuardBeacon.authentic p w ((contact p w _ _).mp h)
  rw [jump,actual]
  exact noMore _ _ _ _

theorem result : pair p w ↔ GuardBeacon.seen p w := by
  constructor
  · rintro ⟨k,⟨u,g,h⟩,⟨v,a,b⟩⟩
    exact ⟨k,u,v,(contact _ _ _ _).mp g,h,(contact _ _ _ _).mp a,b⟩
  rintro ⟨k,u,v,g,h,a,b⟩
  exact ⟨k,⟨u,(contact _ _ _ _).mpr g,h⟩,⟨v,(contact _ _ _ _).mpr a,b⟩⟩

end Rule30.Copper.GuardTimer
