import Rule30.CopperTrackEarly

/-! A physical early crossing ends in the same command interval. No canonical packet occurs at any station of the return line before the later emission. -/
namespace Rule30.Copper.Track.Fixture
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move elapsed)
open Duo (active negative)
open Dart (Ray)
set_option maxRecDepth 4096
open Atlas (shiftFlip depth bank rate rank prior advanceBank shiftFrame)
variable (z₀ : Fixture)
open Dart (flight latency)
open Repetition

theorem rising (i j : Nat) (h : i<j) (l : live z₀.prog z₀.input j) :
    z₀.time i<z₀.time j :=
  Nat.mul_lt_mul_of_pos_left (Queue.Binary.earlier z₀.table rfl l h)
    (Nat.mul_pos z₀.positive (by decide))

theorem before : z₀.book<z₀.tick :=
  z₀.rising _ _ (by unfold send;have := z₀.nonempty;omega)
    (fun i h => z₀.ready i (by omega))

theorem enough (w : Word) (e : z₀.path=z₀.a::(!z₀.b)::w) :
    z₀.gap≤4*(z₀.period*2^(z₀.index+1)) := by
  have u : z₀.sender.tap (z₀.index+1)=
      ↑(Atlas.depth z₀.sample (z₀.a::(!z₀.b)::w))-(-z₀.origin) :=
    z₀.loc [] _ _ e
  have l : z₀.sender.tap (z₀.index+2)=
      ↑(Atlas.depth (Atlas.extend z₀.sample z₀.a) ((!z₀.b)::w))-(-z₀.origin) :=
    z₀.loc [z₀.a] _ _ e
  have y : Dart.distance z₀.sample z₀.a≤4*(z₀.period*2^(z₀.index+1)) :=
    (Dart.range z₀.sample z₀.a).2
  unfold gap right left
  rw [u,l,Atlas.depth];omega

def early := z₀.book+flight z₀.gap+latency z₀.gap

theorem window (w v : Word) (e : z₀.path=z₀.a::(!z₀.b)::w)
    (r : (state z₀.prog z₀.input z₀.index).tape=z₀.a::z₀.b::v) :
    z₀.early<z₀.time (z₀.index+1) ∧ z₀.time (z₀.index+1)≤z₀.tick := by
  have p : z₀.index+1≤z₀.send := by unfold send;have := z₀.nonempty;omega
  refine ⟨?_,?_⟩
  · let k := z₀.index
    obtain ⟨_,f,t,_,mv,d,_⟩ := z₀.advance k
      (fun i h => z₀.ready i (by unfold k at *;omega))
    rw [show (state z₀.prog z₀.input k).tape=z₀.a::z₀.b::v from r] at f
    have u : t=Queue.Binary.cost z₀.prog k z₀.a (z₀.b::v) := by
      apply Eq.symm
      apply (mv _).mp
      refine ⟨k,z₀.a,z₀.b::v,?_,(Queue.Binary.duration _ z₀.table ..).symm⟩
      rw [Queue.Fast.shape,Queue.Fast.size];exact f
    have q : 2^k≤t := by rw [u,Queue.Binary.cost,Queue.Binary.pop];split <;> omega
    have q₁ := Nat.mul_le_mul_left z₀.stride q
    have q₂ : 0<z₀.period*2^k := Nat.mul_pos z₀.positive (Nat.two_pow_pos _)
    have q₃ : z₀.stride*2^k=101*(z₀.period*2^k) := by
      rw [stride,Nat.mul_comm z₀.period,Nat.mul_assoc]
    have j : z₀.gap≤4*(z₀.period*2^(k+1)) := z₀.enough w e
    rw [Nat.pow_succ,←Nat.mul_assoc z₀.period] at j
    change z₀.time k+flight z₀.gap+latency z₀.gap<z₀.time (k+1)
    rw [time,time,←d,Nat.mul_add]
    unfold flight latency;split <;> omega
  rcases Nat.eq_or_lt_of_le p with g|g
  · rw [g];exact Nat.le_refl _
  exact Nat.le_of_lt (z₀.rising _ _ g (fun i h => z₀.ready i (by omega)))

theorem blank (j t : Nat) (l : j≤z₀.links) (u : t<z₀.emitted) :
    ¬Queue.Tower.Sentry.Canal.Pulse (run z₀.seed t) (41*↑j) := by
  intro h
  have g := (h.arrival j).1.1
  rw [Int.sub_self,←run_add] at g
  have a : active z₀.a z₀.b := z₀.layout.decision _ _ |>.1.mp
    ⟨t+129*j,(atZero _).mpr g⟩
  have x := (z₀.layout.reported _ _ a).1.2
  have y : z₀.layout.alarm z₀.a=z₀.emitted+129*z₀.links := by
    change z₀.tick+z₀.delay+(latency (z₀.layout.g z₀.a)+129*z₀.links)=_
    unfold emitted;omega
  exact x _ (by omega) g

end Rule30.Copper.Track.Fixture
