import Rule30.WatchHeadCanalSoloExactPadding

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
open Trident (Normal)

variable {P w : Word} {k H : Nat}

def singleton (P w : Word) (k : Nat) := Trident.sum k (TrackBeacon.queue P w k)=2

theorem regular (s : singleton P w k) : Normal k (TrackBeacon.queue P w k) :=
  Or.inr (Nat.le_of_eq ((Trident.terminal _ _).mp s).2.1.symm)

theorem warns (hP : 0<P.length) (s : singleton P w k) :
    Track.Ends (Track.boundary P w) (k+30) ∨
    Track.Ends (Track.boundary P w) (k+20) ∨
    Track.Ends (Track.boundary P w) (k+10) := by
  obtain ⟨u,l,b⟩ := (Trident.terminal _ _).mp s
  rcases TrackSingleton.threshold P w k u l b with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩
  · exact Or.inl ((warn_ends hP).earlier r (by decide))
  · exact Or.inr (Or.inl ((closing_ends hP).earlier r (by decide)))
  exact Or.inr (Or.inr ((pulse_ends hP).earlier r (by decide)))

theorem criterion (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) :
    singleton P w k ↔ H=k+30 ∨ H=k+20 ∨ H=k+10 := by
  constructor
  · intro m
    rcases warns hP m with e|e|e
    · exact Or.inl (h.unique e)
    · exact Or.inr (Or.inl (h.unique e))
    exact Or.inr (Or.inr (h.unique e))
  intro r
  have u : k+6<H := by omega
  exact (Trident.equals _ _ (TrackSingleton.base P) (Trident.Selected.early h u)).mpr
    ((TrackSingleton.exact _ a hP h u).mpr r)

theorem truth (a : Approaches P w) (hP : 0<P.length) (q : Clock) {o : Nat} (p : q.P=2^o) :
    Signal (Trident.trace q k) (phase q k o) (offset q k (TrackBeacon.queue P w k)) ↔
    singleton P w k := by
  have y := (ready q k p).2
  have e := Trident.turn q k
  by_cases s : Normal k (TrackBeacon.queue P w k)
  · rw [normal q k _ s]
    exact ordinary _ _ _ e y _ (Trident.small _ _)
  rw [shortOffset a hP s q]
  exact iff_of_false (isolate _ _ _ e y).2.2.1 (fun h => s (regular h))

theorem observed (a : Approaches P w) (hP : 0<P.length) (q : Clock) {o : Nat} (p : q.P=2^o) :
    (Trident.mask (sign q k o) 1).testBit
      (Triple.timed (TrackSingleton.sender q w) (TrackSingleton.rank k) (date q k o P w))=true ↔
      singleton P w k := by
  rw [timed q k P w o]
  exact truth a hP q p

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
