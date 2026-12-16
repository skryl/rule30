import Rule30.WatchHeadCanalSoloTridentBoard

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

theorem exceptional (s : ¬Normal k (TrackBeacon.queue P w k)) :
    ∃d,0<d ∧ d≤6 ∧ Track.Ends (Track.boundary P w) (k+d) := by
  unfold Normal at s
  exact ⟨_,show 0<(TrackBeacon.queue P w k).length by omega,
    TrackSingleton.shorter (P:=P) (w:=w) (k:=k) (by omega) (by omega)⟩

theorem early (h : Track.Ends (Track.boundary P w) H) (b : k+6<H) :
    Normal k (TrackBeacon.queue P w k) := by
  apply Classical.byContradiction
  intro s
  obtain ⟨_,_,_,f⟩ := exceptional s
  have := h.unique f
  omega

theorem selected (s : Normal k (TrackBeacon.queue P w k)) :
    Alarm (device P w k n 4).x ↔ TrackSingleton.contact (TrackSingleton.base P) k
      (TrackBeacon.queue P w k)=false := by
  rw [alarm _ _ _ _ _ s,←equals _ _ _ s]
  have z : ∀i : Fin 3,(4:Nat).testBit i.val=true ↔ i.val=2 := by decide +kernel
  exact z ⟨_,Nat.lt_succ_of_le (small k (TrackBeacon.queue P w k))⟩

theorem sound (hP : 0<P.length) (m : Alarm (device P w k n 4).x) :
    Weave.Stops (Track.machine P).compile (false,w) := by
  by_cases a : Normal k (TrackBeacon.queue P w k)
  · exact TrackSingleton.liveOnly _ hP ((TrackSingleton.physical ..).mpr ((selected n a).mp m))
  obtain ⟨_,_,_,f⟩ := exceptional a
  exact f.terminal

theorem quiet (hP : 0<P.length)
    (h : ¬Weave.Stops (Track.machine P).compile (false,w)) (k : Nat) :
    ∀t,run (device P w k n 4).x (t+137) 0=run (device P w k n 4).x t 0 := by
  intro t
  apply Classical.byContradiction
  exact fun f => h (sound n hP (k:=k) ⟨t,f⟩)

theorem precise (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) (b : k+6<H) :
    Alarm (device P w k n 4).x ↔ H=k+30 ∨ H=k+20 ∨ H=k+10 :=
  (selected n (early h b)).trans (TrackSingleton.exact (TrackSingleton.base P) a hP h b)

theorem family (a : Approaches P w) (hP : 0<P.length) :
    (∃k,Alarm (device P w k n 4).x) ↔ Weave.Stops (Track.machine P).compile (false,w) := by
  refine ⟨fun ⟨_,m⟩ => sound n hP m,fun h => ?_⟩
  obtain ⟨k,g⟩ := (a h).warning hP
  exact ⟨k,(precise n a hP ((a.thirty hP k).mp g) (k:=k) (by omega)).mpr (Or.inl rfl)⟩

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Trident
