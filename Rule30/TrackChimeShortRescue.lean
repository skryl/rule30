import Rule30.TrackChimeShortRetry

/-! The two unbounded omission counts can vary independently at
every command. The observer carries a cumulative retry count. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1500000

def spent (a b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spent a b i+a i+b i

theorem more (a b : Nat → Nat) {i j : Nat} (h : i≤j) :
    spent a b i≤spent a b j := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e];omega
    have := ih (by omega)
    rw [spent]
    omega

def trials (a b : Nat → Nat) : Choices where
  one i := spent a b i+a i
  two i := spent a b (i+1)
  inside i := by rw [spent];omega
  ahead i j h := Nat.le_trans (more a b (show i+1≤j by omega)) (Nat.le_add_right _ _)

variable {P w : Word} {H : Prop} {n : Nat} (c : Choices)

theorem complete (h : Latch.Emitter P w H) :
    TrackChime.Trio.locked (events P w (row P w) c) ↔ H := by
  have a (i j : Nat) (l : i<j) :
      receipt P w (row P w) c i<receipt P w (row P w) c j := by
    have b := preserves c h i j l
    have q := retries P w (row P w) c j
    omega
  obtain ⟨_,r⟩ := Pulse.Pair.records _ _ (obtained c h) a (phaseAt c h)
  unfold events
  rw [TrackChime.Trio.transport r,TrackTriplet.raw]
  exact TrackTriplet.alignedLock h (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

theorem repeated (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (a b : Nat → Nat) :
    TrackChime.Trio.locked (events Latch.Script.P (Latch.Script.word q s)
      (row Latch.Script.P (Latch.Script.word q s)) (trials a b)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  complete _ (Latch.Script.correct q s)

def delay (P w : Word) (i r s : Nat) := partner P w i s-visit P w i r

theorem apart (P w : Word) (i r s : Nat) (u : r≤s) :
    35*period P w i≤delay P w i r s ∧
    visit P w i r+delay P w i r s=partner P w i s := by
  have v : visit P w i r≤visit P w i s := laterStart _ _ u
  unfold delay partner
  omega

theorem switchedLater (h : Latch.Emitter P w H) (i r s : Nat) (u : r≤s) :
    durationAt (altered (row P w) (visit P w i r)
      (lossAt (row P w) (visit P w i r) (period P w i)) (delay P w i r s)) (period P w i)<
      lossAt (row P w) (partner P w i s) (period P w i) ↔
      TrackTriplet.samples P w i=true := by
  obtain ⟨v,d⟩ := apart P w i r s u
  have a := firstBounds P w i
  have z := (losses h i s).2
  rw [←d] at z
  have b := unequal P w i
  have f := earliest _ _ _ _ _ (by omega) a.1 z b.1
  rw [(times h i r).1,(times h i s).2,
    exactWait (by omega) f (by omega : _<3*period P w i),←earlier]
  omega

end Rule30.TrackChime.Short
