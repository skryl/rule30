import Rule30.CompassQueueFlareRunwayLive

/-! The second set of histories is disjoint from the first. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
open Prefix (End)
open Watched.Control.Motion.Vault.Ray (walk)

theorem distinct {s r : Tape} (h : bits s=bits r) : s=r := by
  revert h
  cases s <;> cases r
  all_goals repeat' first | decide +kernel | rename_i a; cases a

theorem right (s : Tape) : End (start s) 78 := by
  constructor
  · cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
  intro i hi
  rw [show i=42+↑(i-42).toNat by omega,upper s (i-42).toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size s)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem unique {s r : Tape} {t u : Nat}
    (h : run (start s) t=run (start r) u) : s=r ∧ t=u := by
  have f := Edge.later (right s) t
  rw [h] at f
  have e := f.unique (Edge.later (right r) u)
  have q : t=u := by omega
  subst u
  have w : walk (bits s) t=walk (bits r) t := by
    apply Nat.eq_of_testBit_eq
    intro i
    have l := (upper s).run t i
    rw [Ruler.frame,h] at l
    exact l.symm.trans ((upper r).run t i)
  exact ⟨distinct (walkUnique w),rfl⟩

theorem separated {s r : Tape} {t u : Nat}
    (h : run (start s) t=run (Runway.start r) u) : False := by
  have f := Edge.later (right s) t
  rw [h] at f
  have e := f.unique (Edge.later (Runway.right r) u)
  have q : t=u := by omega
  subst u
  have w : walk (bits s) t=walk (Runway.bits r) t := by
    apply Nat.eq_of_testBit_eq
    intro i
    have l := (upper s).run t i
    rw [Ruler.frame,h] at l
    exact l.symm.trans ((Runway.upper r).run t i)
  have g : start s 42=Runway.start r 42 := congrArg (fun z => place z 42) (walkUnique w)
  rw [(select s).1,(select r).2] at g
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
