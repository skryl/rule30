import Rule30.TrackFlagRecallHistory

/-! A scheduled listener can skip any block already in progress
at startup. Every possible answer at or after the square of its
starting tick agrees with an uninterrupted reader. Here r and t
are ordinary absolute ticks and the supplied stream begins at r. -/
namespace Rule30.TrackPairRead.Recall
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (edge epoch)
open TrackFlag.Slate.Shift (strobe)
open Solo (Stamp input)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {p : CTS.Program} {t r : Nat} {f : Nat → Bool}

def listen (p : CTS.Program) (g : Nat → Bool) (r t : Nat) :=
  if r≤edge p (base (epoch p t)) then query p (fun i => g (i-r)) t else false

theorem eligible (h : r≤edge p (base (epoch p t))) :
    listen p (fromTick f r) r t=query p f t := by
  rw [listen,if_pos h]
  apply factors
  intro i g
  dsimp only [fromTick]
  rw [Nat.add_sub_of_le (Nat.le_trans h (earliest g))]

theorem noExtra (p : CTS.Program) (f : Nat → Bool) (r t : Nat)
    (h : listen p (fromTick f r) r t=true) : query p f t=true := by
  by_cases d : r≤edge p (base (epoch p t))
  · rwa [eligible d] at h
  rw [listen,if_neg d] at h
  contradiction

theorem bySquare (p : CTS.Program) (f : Nat → Bool) (l : r*r≤t) :
    listen p (fromTick f r) r t=query p f t := by
  by_cases d : due p t
  · apply eligible
    by_cases h : edge p (base (epoch p t))≤r
    · have m := Nat.le_trans (Nat.mul_le_mul_right _ h) (quadratic d l)
      exact False.elim (Nat.not_lt.mpr m (before d))
    omega
  simp [listen,query,d]

theorem agrees (s : Stamp p) (w : Word) (l : r*r≤t) :
    let f := input (strobe p) ((Queue.code p).row w)
    listen p (fromTick f r) r t=Solo.hit p f t :=
  (bySquare _ _ l).trans (atTick s w t)

theorem tail (s : Stamp p) (w : Word) (r cut : Nat) :
    let f := input (strobe p) ((Queue.code p).row w)
    (∃t,cut<t ∧ listen p (fromTick f r) r t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,l,h⟩
    exact (Solo.tail s w cut).mp ⟨t,l,(atTick s w t).symm.trans (noExtra _ _ _ _ h)⟩
  intro h
  obtain ⟨t,l,u⟩ := (Solo.tail s w (cut+r*r)).mpr h
  exact ⟨t,by omega,(agrees s w (r:=r) (t:=t) (by omega)).trans u⟩

end Rule30.TrackPairRead.Recall
