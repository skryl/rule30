import Rule30.CopperGuardReelResult
import Rule30.CopperDartBounds
/-! Every physical Wicket decision, including cancel, precedes the
next moving command. Accepted reports reach site 2 after the actual
first empty state. The moving parser includes that state. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)
open Queue.Fast (Clock Top)
open DoubleTape (Returns)
open Fuse (count epoch strobe current payload)
open Queue.Binary (age parse)
open Queue.Flare.Focus.Path (live)
variable (n : Nat) (a b : Bool)

theorem parseAt (j : Nat) (l : live Flag.program (Fuse.input n a b) j) :
    let c := sender n a b
    let t := strobe n a b j
    let s := current n a b j
    Queue.Binary.State c s t ∧ parse c 18 (c.row t) j s.tape=true ∧
      ((∃d,Queue.Binary.Move c Flag.shape (c.row t) d) ↔ ¬CTS.halted s) := by
  let c := sender n a b
  obtain ⟨f,u,v⟩ := Queue.Binary.reaches (c:=c) rfl l
  have z : Queue.Binary.State c (current n a b j) (strobe n a b j) := ⟨j,f,u,v⟩
  rw [show (Queue.Fast.raw Flag.program).length=18 by decide] at v
  have q := (Queue.Binary.transition c (loaded n a b) z).1
  rw [show Queue.Fast.shape Flag.program=Flag.shape by decide] at q
  exact ⟨z,(Queue.Binary.parsed c u v ..).mpr ⟨rfl,rfl⟩,q⟩

theorem beforeNext :
    (layout n).visit+30<Dart.time true n a b (count n+1) := by
  let k := count n
  have p := advance n a b k (Fuse.lives n a b k (Or.inr (Nat.le_refl _)))
  obtain ⟨w,z⟩ := Fuse.generatedPair n a b
  obtain ⟨_,f,t,_,mv,d,_⟩ := p
  rw [show current n a b k=Flag.cfg 1 (payload n a b) from Fuse.generated n a b] at f
  rw [z] at f
  have e : t=Queue.Binary.cost Flag.program k a (b::w) := by
    apply Eq.symm
    apply (mv _).mp
    refine ⟨k,a,b::w,f,?_⟩
    rw [←show Queue.Fast.shape Flag.program=Flag.shape by decide]
    exact (Queue.Binary.duration _ (loaded n a b) ..).symm
  have q : 2^k≤t := by rw [e,Queue.Binary.cost,Queue.Binary.pop];split <;> omega
  have q₁ := Nat.mul_le_mul_left (Dart.stride true n b) q
  have q₂ := Nat.mul_le_mul_right (2^k) (Dart.minimum true n b)
  have q₃ := Nat.two_pow_pos k
  have v : (layout n).travel=2*(128*2^(k+1)) := rfl
  rw [Nat.pow_succ] at v
  change strobe n a b (count n)+t=strobe n a b (count n+1) at d
  have r : (layout n).time=Dart.time true n a b (count n) :=
    (command n b).trans (Dart.launched true n a b).symm
  rw [Socket.visit,Socket.contact,r,Dart.time,Dart.time,←d,Nat.mul_add]
  omega

theorem afterEmpty (i : Nat) (h : Listener.hit (seed n a b) i) :
    ∃j,live Flag.program (Fuse.input n a b) j ∧
       CTS.halted (current n a b j) ∧
       Dart.time true n a b (count n+1)≤Dart.time true n a b j ∧
       Dart.time true n a b j<i+1 := by
  obtain ⟨d,e⟩ := (proper n a b i).mp h
  obtain ⟨j,v,z⟩ := Dart.terminal n a b e
  refine ⟨j,v,z,?_,?_⟩
  · have u : count n+1≤j := by
      by_cases f : j≤count n
      · exact False.elim (Fuse.alive n a b j f z)
      omega
    rcases Nat.eq_or_lt_of_le u with rfl|r
    · exact Nat.le_refl _
    exact Nat.le_of_lt (Dart.rising true n a b _ _ r v)
  have r : Dart.time true n a b j<(layout n).links := Dart.budget true n a b j v z
  rw [d,Stop.arrival,Socket.date,due,Socket.station]
  omega

end Rule30.Copper.GuardReel
