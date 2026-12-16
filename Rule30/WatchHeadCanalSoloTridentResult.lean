import Rule30.WatchHeadCanalSoloTridentDecoy

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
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

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

namespace Selected

variable {P w : Word} {k H : Nat} (n : Nat)
open Weave.Counter (Program)

theorem exclusion (hP : 0<P.length) (h : ¬Weave.Stops (Track.machine P).compile (false,w))
    (k : Nat) (l : TrackBeacon.queue P w k≠[]) :
    let c := device P w k n 4
    let r := TrackSingleton.rank k
    ¬Alarm c.x ∧
    (∀i,i<14 → atTime P w k<decoy k P w i ∧
      decoy k P w i+1<TrackSingleton.tick (TrackSingleton.base P) P w (k+1)) ∧
    ∀i t j,0≤j → Ruler.frame c.x (decoy k P w i+t) (c.tap r+j)=
      model (TrackSingleton.base P) k (order P) 2 t j := by
  have s : Normal k (TrackBeacon.queue P w k) := by
    apply Classical.byContradiction;intro a
    obtain ⟨_,_,_,f⟩ := exceptional a
    exact h f.terminal
  have u := TrackSingleton.live (TrackSingleton.base P) hP h k
  have z : sum k (TrackBeacon.queue P w k)≠2 := by
    intro d
    have := (equals _ _ (TrackSingleton.base P) s).mp d
    rw [u] at this;cases this
  exact aliases _ _ _ n s l (by have := small k (TrackBeacon.queue P w k);omega)

theorem spaced (P w : Word) (k i : Nat) : decoy k P w i<decoy k P w (i+1) := by
  have := positive (TrackSingleton.base P) k
  unfold decoy fake
  rw [Nat.mul_succ];omega

theorem uniformSocket : ∀P k,rack (sign P k) 4=Triple.mount false (Triple.expand 12) := by
  intro P k
  rw [rack,lookup,haltOnly]

theorem fixed {m : Nat} (p : Weave.Counter.Program (Fin m)) (s : Two.Config (Fin m)) :
    (∃k,Alarm (device Twin.Fixed.P (TrackSingleton.input p s) k n 4).x) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (family n (Twin.approaches Universal.program (Universal.initial p s))
    (List.length_pos_iff.mpr Twin.Fixed.nonempty)).trans (Twin.Fixed.correct p s)

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
