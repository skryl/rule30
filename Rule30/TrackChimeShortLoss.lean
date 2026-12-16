import Rule30.TrackChimeShortRanks

/-! The two first breaks occur at the same pair of relative times on
every retry. The order of those two times is the live head bit. -/
namespace Rule30.TrackChime.Short
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open Pulse.Pair (Prompt)
set_option Elab.async false
set_option maxHeartbeats 1500000

def Loss (x : Row) (t n : Nat) := 5≤n ∧ Prompt (probe x t) (n-5) true

theorem first (P w : Word) (i k : Nat) (l : k%2=1) :
    Loss (row P w) (period P w i*k) (lag P w i) := by
  have e := boundsAt P w i
  exact ⟨by omega,prompt (front P w i k l) e.2.2 (by omega)⟩

theorem later (P w : Word) (i k : Nat) (l : k%4=2) :
    Loss (row P w) (period P w i*k) (delayed P w i) := by
  have e := boundsAt P w i
  have v := delayBound P w i
  exact ⟨by omega,prompt (rear P w i k l) v.2.2 (by omega)⟩

def initialLoss (P w : Word) (i : Nat) := duration P w i (TrackTriplet.samples P w i)
def finalLoss (P w : Word) (i : Nat) := duration P w i (!TrackTriplet.samples P w i)

variable {P w : Word} {H : Prop} {i : Nat}

theorem attempt (P w : Word) (i k : Nat) (b : Bool) (z : k%4=2+b.toNat) :
    Loss (row P w) (period P w i*k) (duration P w i b) ∧
    Loss (row P w) (period P w i*(k+35)) (duration P w i (!b)) := by
  cases b with
  | false =>
    change k%4=2 at z
    simp only [duration,Bool.not_false,Bool.false_eq_true,if_false,if_true]
    exact ⟨later P w i k z,first P w i (k+35) (by omega)⟩
  | true =>
    change k%4=3 at z
    simp only [duration,Bool.not_true,Bool.false_eq_true,if_false,if_true]
    exact ⟨first P w i k (by omega),later P w i (k+35) (by omega)⟩

theorem losses (h : Latch.Emitter P w H) (i r : Nat) :
    Loss (row P w) (visit P w i r) (initialLoss P w i) ∧
    Loss (row P w) (partner P w i r) (finalLoss P w i) := by
  have z := residue4 h i
  rw [partner,visit,opening h,Nat.mul_comm (offset r),←Nat.mul_add,
    Nat.mul_comm 35,←Nat.mul_add,initialLoss,finalLoss]
  apply attempt
  unfold offset
  omega

theorem ages (P w : Word) (i : Nat) :
    5+3*i≤lag P w i ∧ lag P w i<delayed P w i ∧
    delayed P w i≤2*period P w i+6 ∧ 2147483648≤period P w i :=
  ⟨(boundsAt P w i).1,(delayBound P w i).1,(delayBound P w i).2.1,Pulse.Pair.long P w 1 i⟩

theorem firstBounds (P w : Word) (i : Nat) :
    5≤initialLoss P w i ∧ initialLoss P w i<3*period P w i ∧
    5≤finalLoss P w i ∧ finalLoss P w i<3*period P w i := by
  have := ages P w i
  unfold initialLoss finalLoss duration
  cases TrackTriplet.samples P w i <;> simp <;> omega

def durationAt (p : Nat → Bool) (q : Nat) := 5+Odometer.first p (3*q)
def lossAt (x : Row) (t q : Nat) := durationAt (probe x t) q

theorem exactWait {p : Nat → Bool} {q n : Nat} (a : 5≤n)
    (b : Prompt p (n-5) true) (c : n<3*q) : durationAt p q=n := by
  obtain ⟨_,f,z⟩ := Odometer.first_spec p (3*q)
  have k : n-5≤Odometer.first p (3*q) := by
    by_cases d : Odometer.first p (3*q)<n-5
    · have := z (b.1 _ d)
      omega
    omega
  unfold durationAt
  by_cases d : n-5<Odometer.first p (3*q)
  · have q' : p (n-5)=false := f _ d
    rw [b.2] at q'
    contradiction
  omega

theorem times (h : Latch.Emitter P w H) (i r : Nat) :
    lossAt (row P w) (visit P w i r) (period P w i)=initialLoss P w i ∧
    lossAt (row P w) (partner P w i r) (period P w i)=finalLoss P w i := by
  obtain ⟨a,b⟩ := losses h i r
  have v := firstBounds P w i
  exact ⟨exactWait a.1 a.2 v.2.1,exactWait b.1 b.2 v.2.2.2⟩

theorem earlier (P w : Word) (i : Nat) :
    initialLoss P w i<finalLoss P w i ↔ TrackTriplet.samples P w i=true := by
  have := (ages P w i).2.1
  unfold initialLoss finalLoss duration
  cases TrackTriplet.samples P w i <;> simp <;> omega

theorem cone (h : Latch.Emitter P w H) (i r : Nat) :
    ((visit P w i r:Int)+↑(lossAt (row P w) (visit P w i r) (period P w i))+
        (station (partner P w i r)-station (visit P w i r))<
      (partner P w i r:Int)+↑(lossAt (row P w) (partner P w i r) (period P w i))) ↔
      TrackTriplet.samples P w i=true := by
  have z := times h i r
  rw [z.1,z.2,←earlier]
  unfold station
  omega

end Rule30.TrackChime.Short
