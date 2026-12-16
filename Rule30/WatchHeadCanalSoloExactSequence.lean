import Rule30.WatchHeadCanalSoloExactBoard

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

theorem precise (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) :
    Alarm (device P w k n).x ↔ H=k+30 ∨ H=k+20 ∨ H=k+10 :=
  (alarm P w k n a hP).trans (criterion a hP h)

theorem datesOnly (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) :
    raw P k (live P w) (atTime P w k) ↔ H=k+30 ∨ H=k+20 ∨ H=k+10 :=
  (contact P w k a hP).trans (criterion a hP h)

theorem sound (a : Approaches P w) (hP : 0<P.length) (m : Alarm (device P w k n).x) :
    Weave.Stops (Track.machine P).compile (false,w) := by
  rcases warns hP ((alarm _ _ _ _ a hP).mp m) with e|e|e <;> exact e.terminal

theorem quiet (a : Approaches P w) (hP : 0<P.length)
    (h : ¬Weave.Stops (Track.machine P).compile (false,w)) (k : Nat) :
    ∀t,run (device P w k n).x (t+137) 0=run (device P w k n).x t 0 := by
  intro t
  apply Classical.byContradiction
  exact fun f => h (sound n a hP (k:=k) ⟨t,f⟩)

theorem ordered (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) :
    atTime P w (H-30)+1<atTime P w (H-20) ∧ atTime P w (H-20)+1<atTime P w (H-10) := by
  obtain ⟨x,y⟩ := TrackSingleton.train (TrackSingleton.base P) a hP h
  have e (i : Nat) (f : dates i) := window (TrackSingleton.base P) (H-i) (TrackSingleton.power P) P w
    (by intro g;have z := (y i f).2.2;rw [g] at z;cases z)
  have p := e 30 (Or.inl rfl)
  have q := e 20 (Or.inr (Or.inl rfl))
  have r := e 10 (Or.inr (.inr rfl))
  have l := TrackSingleton.times (TrackSingleton.base P) (P:=P) (w:=w) (H-30+1) (H-20) (by omega)
  have m := TrackSingleton.times (TrackSingleton.base P) (P:=P) (w:=w) (H-20+1) (H-10) (by omega)
  exact ⟨Nat.lt_trans p.2 (Nat.lt_trans l q.1),Nat.lt_trans q.2 (Nat.lt_trans m r.1)⟩


theorem shared (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) (d : Nat) (u : dates d) :
    let c := device P w (H-d) n
    Alarm c.x ∧
      ∀b,dates b → TrackSingleton.rank (H-b)=3*H+1 ∧
        raw P (H-b) c (atTime P w (H-b)) := by
  obtain ⟨x,y⟩ := Trident.Selected.terminalBand a hP h
  have e (i : Nat) (f : dates i) : H=H-i+30 ∨ H=H-i+20 ∨ H=H-i+10 := by
    unfold dates at f;omega
  dsimp only
  refine ⟨(precise n a hP h).mpr (e d u),?_⟩
  intro b hb
  refine ⟨(y b hb).1,?_⟩
  have l := (datesOnly a hP h).mpr (e b hb)
  have g : TrackSingleton.rank (H-b)=TrackSingleton.rank (H-d) :=
    (y b hb).1.trans (y d u).1.symm
  have z (t : Nat) : Triple.timed (device P w (H-d) n) (TrackSingleton.rank (H-b)) t=
      Triple.timed (live P w) (TrackSingleton.rank (H-b)) t := by
    rw [g]
    unfold Triple.timed;rw [preserves,preserves]
  rw [raw,z]
  exact l

end Selected
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
