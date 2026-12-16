import Rule30.CouplerDartEncode

/-! A packet is emitted during the command reading the generated pair.
A long enough route reports after every live source command, without a
deadline check at the receiver. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Flag (program detected)
open Fuse (input count epoch strobe current payload)
set_option maxRecDepth 4096

variable (n : Nat) (a b : Bool)

theorem fast : emitted n<tick n+640*2^(count n) := by
  have y : (rig n).g true≤4*(128*2^(count n+1)) := (Dart.range (sample (count n)) true).2
  have z := Nat.two_pow_pos (count n)
  rw [Nat.pow_succ] at y
  rw [emitted,Dart.Socket.contact,flight,tick,latency]
  split <;> omega

theorem during : emitted n<Dart.time true n a b (count n+1) := by
  let k := count n
  have p := advance n a b k (Fuse.lives n a b k (Or.inr (Nat.le_refl _)))
  obtain ⟨w,z⟩ := Fuse.generatedPair n a b
  obtain ⟨_,f,t,_,mv,d,_⟩ := p
  rw [show current n a b k=Flag.cfg 1 (payload n a b) from Fuse.generated n a b] at f
  rw [z] at f
  have e : t=Queue.Binary.cost program k a (b::w) := by
    apply Eq.symm
    apply (mv _).mp
    refine ⟨k,a,b::w,f,?_⟩
    rw [←show Queue.Fast.shape program=Flag.shape by decide]
    exact (Queue.Binary.duration _ (table n a b) ..).symm
  have q : 2^k≤t := by rw [e,Queue.Binary.cost,Queue.Binary.pop];split <;> omega
  have j := Nat.mul_le_mul (Dart.minimum true n b) q
  change strobe n a b (count n)+t=strobe n a b (count n+1) at d
  refine Nat.lt_of_lt_of_le (fast n) ?_
  rw [←launched n a b,Dart.time,Dart.time,←d,Nat.mul_add]
  exact Nat.add_le_add_left j _

theorem timely (i : Nat) (l : live program (input n a b) i) (e : active a b) :
    Dart.time true n a b i<date n := by
  obtain ⟨j,v,z⟩ := Dart.terminal n a b e
  have u : i≤j := Nat.le_of_not_lt (fun r => l _ r z)
  have d : Dart.time true n a b j<Dart.links true n := Dart.budget true n a b j v z
  have w : Dart.time true n a b i≤Dart.time true n a b j := by
    rcases Nat.eq_or_lt_of_le u with rfl|f
    · exact Nat.le_refl _
    exact Nat.le_of_lt (Dart.rising true n a b _ _ f v)
  unfold date Dart.Socket.alarm
  have f : (rig n).links=Dart.links true n := rfl
  omega

theorem sequence (e : active a b) :
    ∃ j, live program (input n a b) j ∧ CTS.halted (current n a b j) ∧
      emitted n<Dart.time true n a b (count n+1) ∧
      Dart.time true n a b (count n+1)≤Dart.time true n a b j ∧
      Dart.time true n a b j<date n := by
  obtain ⟨j,v,z⟩ := Dart.terminal n a b e
  refine ⟨j,v,z,during n a b,?_,timely n a b j v e⟩
  have l : count n+1≤j := by
    by_cases h : j≤count n
    · exact False.elim (Fuse.alive n a b j h z)
    omega
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · exact Nat.le_refl _
  exact Nat.le_of_lt (Dart.rising true n a b _ _ g v)

end Rule30.Coupler.FixedPair
