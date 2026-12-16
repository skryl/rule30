import Rule30.WatchHeadCanalSoloExactSequence

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Fast (Clock)
open TrackBeacon (Word queue tip)
open TrackSingleton (age rank place scale unit adjust pointer goal elapsed tick epoch)
set_option maxHeartbeats 350000
open Trident (Turns Changes cross)

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

namespace Selected

variable {P w : Word} {k H : Nat} (n : Nat)
open Trident.Selected (dates)
open Weave.Counter (Program)

theorem family (a : Approaches P w) (hP : 0<P.length) :
    (∃k,Alarm (device P w k n).x) ↔ Weave.Stops (Track.machine P).compile (false,w) := by
  refine ⟨fun ⟨_,m⟩ => sound n a hP m,fun h => ?_⟩
  obtain ⟨k,g⟩ := (a h).warning hP
  exact ⟨k,(precise n a hP ((a.thirty hP k).mp g) (k:=k)).mpr (Or.inl rfl)⟩

def Three (g : Nat → Prop) :=
  ∃j,∀k,g k ↔ k=j ∨ k=j+10 ∨ k=j+20

theorem exactlyThree (a : Approaches P w) (hP : 0<P.length) :
    Three (fun k => Alarm (device P w k n).x) ↔
      Weave.Stops (Track.machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,z⟩
    exact sound n a hP ((z j).mpr (Or.inl rfl))
  intro h
  obtain ⟨j,r⟩ := (a h).warning hP
  have u := (a.thirty hP j).mp r
  refine ⟨j,fun k => ?_⟩
  dsimp only
  rw [precise n a hP u]
  omega

theorem oneOrbit (a : Approaches P w) (hP : 0<P.length) :
    Three (fun k => raw P k (live P w) (atTime P w k)) ↔
      Weave.Stops (Track.machine P).compile (false,w) := by
  simp only [←mounted P w _ 0]
  exact exactlyThree 0 a hP

theorem aliases (P w : Word) (k L : Nat) :
    ∃t,L≤t ∧ raw P k (device P w k n) t := by
  let p := mode P k
  have s : (Trident.mask p 1).testBit (2*Bool.toNat false+p.toNat)=true := by
    have y : ∀b,(Trident.mask b 1).testBit (2*Bool.toNat false+b.toNat)=true := by decide +kernel
    exact y p
  exact Triple.noDate (device P w k n) k L _ false p s

theorem rejected (a : Approaches P w) (hP : 0<P.length)
    (s : ¬singleton P w k) (L : Nat) :
    let c := device P w k n
    ¬Alarm c.x ∧ ∃t,L≤t ∧ raw P k c t :=
  ⟨fun m => s ((alarm _ _ _ _ a hP).mp m),aliases n P w k L⟩

theorem fixed {m : Nat} (p : Weave.Counter.Program (Fin m)) (s : Two.Config (Fin m)) :
    Three (fun k => Alarm (device Twin.Fixed.P (TrackSingleton.input p s) k n).x) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (exactlyThree n (Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Twin.Fixed.nonempty)).trans (Twin.Fixed.correct p s)

theorem fixedOrbit {m : Nat} (p : Weave.Counter.Program (Fin m)) (s : Two.Config (Fin m)) :
    let w := TrackSingleton.input p s
    let P := Twin.Fixed.P
    Three (fun k => raw P k (live P w) (atTime P w k)) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (oneOrbit (Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Twin.Fixed.nonempty)).trans (Twin.Fixed.correct p s)

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
