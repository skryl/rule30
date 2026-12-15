import Rule30.CompassQueueFlareRunwaySource

/-! A known blank eastern tail makes all seven histories
disjoint, including ticks after the first report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
open Prefix (End)
open Watched.Control.Motion.Vault.Ray (walk hop hop_bit)

theorem hopUnique {p q : Nat} (e : hop p=hop q) : p=q := by
  have shift (n i : Nat) (l : p+q<n+i) : p.testBit i=q.testBit i := by
    induction n generalizing i with
    | zero =>
      rw [Nat.testBit_lt_two_pow (Nat.lt_trans (by omega : p<i) Nat.lt_two_pow_self),
        Nat.testBit_lt_two_pow (Nat.lt_trans (by omega : q<i) Nat.lt_two_pow_self)]
    | succ n ih =>
      have h := congrArg (fun z : Nat => z.testBit i) e
      dsimp only at h
      rw [hop_bit,hop_bit,ih (i+1) (by omega),ih (i+2) (by omega)] at h
      exact (show ∀ a b c d,localRule a c d=localRule b c d → a=b by decide) _ _ _ _ h
  exact Nat.eq_of_testBit_eq (fun i => shift (p+q+1) i (by omega))

theorem walkUnique {p q t : Nat} (e : walk p t=walk q t) : p=q := by
  induction t with
  | zero => exact e
  | succ t ih => exact ih (hopUnique e)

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

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway
