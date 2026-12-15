import Rule30.CompassBellApertureSevenSoundComparison

/-! For any pair of certified opposite histories, a first mark
strictly past the initial tape suffices for calibration. The
other input can have any length. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Flare
open Focus.Path renaming state → sourceAt
open SparseTag (Bits)

private def split : Nat → Nat → Nat × Nat
  | 0,d => (1,d)
  | k+1,d => if d%2=1 then (2^(k+1),d) else split k (d/2)

private theorem factors {k d : Nat} (h : ¬2^k∣d) :
    d*(split k d).1=2^k*(split k d).2 ∧ (split k d).2%2=1 := by
  induction k generalizing d with
  | zero => exact False.elim (h (by simp))
  | succ k ih =>
    by_cases e : d%2=1
    · simp [split,e,Nat.mul_comm]
    have u : d=2*(d/2) := by omega
    have a : ¬2^k∣d/2 := by
      rintro ⟨m,v⟩
      exact h ⟨m,by rw [Nat.pow_succ',Nat.mul_assoc,←v];exact u⟩
    obtain ⟨g,f⟩ := ih a
    rw [split,if_neg e]
    refine ⟨?_,f⟩
    rw [Nat.pow_succ',Nat.mul_assoc 2,←g,←Nat.mul_assoc,←u]

structure Late where
  plan : Plan.Target
  raw : Bool → Bits
  index : Nat
  late : (raw true).length<index
  before : Couple.Path plan (raw true) index
  marked : plan.marked (sourceAt plan.prog (raw true) index)
  sustained : ∀i,Couple.Path plan (raw false) i

namespace Late
variable (q : Late)

def gap := (ignite 0 (q.raw true)-ignite 0 (q.raw false))+
  (ignite 0 (q.raw false)-ignite 0 (q.raw true))

theorem separates :
    ignite 0 (q.raw false)=ignite 0 (q.raw true)+q.gap ∨
    ignite 0 (q.raw true)=ignite 0 (q.raw false)+q.gap := by unfold gap;omega

theorem different : q.raw false≠q.raw true := by
  intro e
  have h := (q.sustained (q.index+1) q.index (by omega)).2
  rw [e] at h
  exact h q.marked

theorem separated : ¬2^(3*q.index+1)∣q.gap := by
  intro g
  have l : Fast.precision 0 (q.raw true)≤3*q.index+1 := by
    have e := q.late
    unfold Fast.precision
    omega
  have v : 2^(Fast.precision 0 (q.raw true))∣q.gap :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 l) g
  apply q.different
  apply (Fast.comparison 0 _ _).mp
  rcases q.separates with e|e
  · rw [e,←Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd v,Nat.add_zero]
  rw [e,←Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd v,Nat.add_zero]

def compile : Pair where
  plan := q.plan
  raw := q.raw
  index := q.index
  gap := q.gap
  stride := (split (3*q.index+1) q.gap).1
  copies := (split (3*q.index+1) q.gap).2
  separates := q.separates
  aligned := (factors q.separated).1
  odd := (factors q.separated).2
  before := q.before
  marked := q.marked
  sustained := q.sustained

end Late
end Rule30.Watched.Control.Seven.Edge.Sound.Envelope
