import Rule30.CompassQueueFlareRetryCommands

/-! Recover the original bits from the same end as in Retry.
The fixed patch location makes the end also give the elapsed time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
open Prefix (End)
open Watched.Control.Motion.Vault.Ray (walk)

theorem right (a b : Bool) : End (start a b) 78 := by
  constructor
  · cases a <;> cases b <;> decide
  intro i hi
  rw [show i=42+↑(i-42).toNat by omega,upper a b (i-42).toNat]
  have h : fuel a b<2^37 := by cases a <;> cases b <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem unique {a b c d : Bool} {t u : Nat}
    (h : run (start a b) t=run (start c d) u) : a=c ∧ b=d ∧ t=u := by
  have f := Edge.later (right a b) t
  rw [h] at f
  have e := f.unique (Edge.later (right c d) u)
  have q : t=u := by omega
  subst u
  have s : walk (Decode.seed a b) t=walk (Decode.seed c d) t := by
    apply Nat.eq_of_testBit_eq
    intro i
    have l := ((upper a b).higher 17).run t i
    have r := ((upper c d).higher 17).run t i
    rw [Ruler.frame,h] at l
    exact l.symm.trans r
  have g := Decode.decode a b t
  rw [s,Decode.decode] at g
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
