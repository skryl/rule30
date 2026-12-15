import Rule30.ForwardLoomRecordReturn

/-! For the two independent arms, even the strobe can be fixed
by length. No arm counts are supplied to the installer. -/
namespace Rule30.SparseTag.Record
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank)
open Duel (terms)

def common (xs : Bits) := Tuned.age (size xs)

variable (m n : Nat) (b : Bool)

theorem arms : size (terms m n)=Duel.size m n :=
  (length (terms m n) false).symm.trans (Duel.length m n false)

theorem reserved :
    (station (terms m n) (common (terms m n))).reserve=Duel.budget (Duel.size m n) := by
  change max (Duel.budget (size (terms m n))) (Tuned.ticks (size (terms m n)))=_
  rw [arms,Nat.max_eq_left (Tuned.limit m n)]

theorem tie : common (terms m m)=age (terms m m) := by
  rw [common,age,arms,Tuned.even];rfl

theorem uniform :
    detector.eventually ((code common).row (Duel.raw m n b)) ↔
      Reaches (CTS.initial program (Duel.raw m n b)) := by
  change detector.eventually ((code common).row (raw (terms m n) b)) ↔
    Reaches (CTS.initial program (raw (terms m n) b))
  rw [encoded]
  by_cases a : m=n
  · subst n
    rw [tie,←encoded _ _ age,detects]
  rw [choice,source,Duel.value,or_iff_left_of_imp (by intro _;omega),
    or_iff_left_of_imp (by intro _;omega)]

theorem uniformEdit :
    detector.eventually (edit (terms m n) (common (terms m n)) b) ↔ m≠n ∨ b=false := by
  rw [swapped,Duel.value]
  by_cases a : m=n
  · subst n
    rw [tie,receives]
    simp
  exact iff_of_true (Or.inl (by omega)) (Or.inl a)

theorem unique (i : Nat) (v : Bits) :
    let c := clock (terms m n) (common (terms m n)) b
    c.parse (c.row (common (terms m n))) (3*i) v=true ↔
      (m=Tuned.middle (Duel.size m n) ∧ b=true) ∧
        i=Duel.index m n ∧ v=Tuned.output (Duel.size m n) := by
  dsimp only
  rw [←Tuned.identifies,common,arms]
  apply (clock (terms m n) (Tuned.age (Duel.size m n)) b).isolated
    (w:=Duel.raw m n b) rfl (Tuned.central m n)
  · rw [Tuned.reference,Duel.length,Tuned.dimensions]
    unfold Duel.index
    omega
  rw [Duel.length]
  unfold Duel.index
  omega

end Rule30.SparseTag.Record
