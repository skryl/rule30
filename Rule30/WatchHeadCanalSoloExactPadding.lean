import Rule30.WatchHeadCanalSoloExactOrbit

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

theorem endPhase (a : Approaches P w) (hP : 0<P.length)
    (h : Track.Ends (Track.boundary P w) H) : H%8=0 := by
  obtain ⟨i,e⟩ := (a h.terminal).warning hP
  have g := h.unique ((a.thirty hP i).mp e)
  have v : TrackBeacon.queue P w i=true::TrackSingleton.pad 9 := congrArg CTS.Config.tape e
  have x := TrackSingleton.phase (P:=P) (w:=w) (k:=i) (by rw [v];simp)
  rw [TrackSingleton.state,e] at x
  change 2=i%8 at x
  omega

theorem residual (a : Approaches P w) (hP : 0<P.length)
    (s : ¬Normal k (TrackBeacon.queue P w k)) :
    let u := TrackBeacon.queue P w k
    TrackBeacon.tip u=false ∧ TrackSingleton.pointer k u.length=fraction k := by
  unfold Normal at s
  have z := TrackSingleton.shorter (P:=P) (w:=w) (k:=k) (by omega) (by omega)
  have p := endPhase a hP z.2
  have low := (TrackSingleton.guarded P w k).1.short z.1
  dsimp only
  constructor
  · rw [low]
    cases h : (TrackBeacon.queue P w k).length with
    | zero => rfl
    | succ j => rw [TrackSingleton.pad,List.replicate_succ];rfl
  rcases TrackSingleton.positions k with ⟨f,g,v⟩|⟨f,g,v⟩|⟨f,g,v⟩|f
  · rw [TrackSingleton.pointer,fraction,TrackSingleton.place,depth,TrackSingleton.ahead,
      TrackSingleton.goal,f,show (TrackBeacon.queue P w k).length=6 by omega]
    decide
  · rw [TrackSingleton.pointer,fraction,TrackSingleton.place,depth,TrackSingleton.ahead,
      TrackSingleton.goal,f,show (TrackBeacon.queue P w k).length=4 by omega]
    decide
  · rw [TrackSingleton.pointer,fraction,TrackSingleton.place,depth,TrackSingleton.ahead,
      TrackSingleton.goal,f,show (TrackBeacon.queue P w k).length=2 by omega]
    decide
  omega

theorem shortOffset (a : Approaches P w) (hP : 0<P.length)
    (s : ¬Normal k (TrackBeacon.queue P w k)) (q : Clock) :
    offset q k (TrackBeacon.queue P w k)=fine q k := by
  obtain ⟨x,y⟩ := residual a hP s
  rw [offset,shiftUnits,x,Bool.toNat_false,Nat.mul_zero,Nat.zero_add,y];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Exact
