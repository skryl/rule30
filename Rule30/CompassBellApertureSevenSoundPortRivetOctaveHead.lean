import Rule30.CompassBellApertureSevenSoundPortRivetOctaveEdit

/-! The high immediately preceding the physical singleton
and the singleton itself are the two source heads. The alarm
arises on the displayed result of the second command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

variable {w : Word} {x : Row}

theorem sentinel (w : Word) (x : Row) :
    run (mount w x) (decideAt w.length-1) (target w.length-1)=true := by
  let ps:=frontOps w.length w++holds w.length
  have e : ops w=ps++Rail.hold::[Rail.toggle true] := by
    simp [ps,ops,through,pad,holds,List.replicate_succ',List.append_assoc]
  have h : ps.length=3*w.length+2 := by
    simp only [ps,List.length_append,frontOpsLength,holds,List.length_replicate]
    omega
  have a := (Rail.readout ps [Rail.toggle true] Rail.hold (origin w.length)
    (Rail.finish (length w.length) 0) x).1.last.1
  have f : mount w x=Rail.board (ops w) (origin w.length) (Rail.finish (length w.length) 0) x := by
    rw [mount,Rail.install,(lengths w).2.1];rfl
  rw [←e,←f,←run_add,show Rail.ticks ps+7=decideAt w.length-1 by unfold Rail.ticks decideAt;omega,
    show Rail.station (origin w.length) ps-7=target w.length-1 by
      unfold Rail.station origin target Rail.location;omega] at a
  exact a

theorem couple (g : x (origin w.length)=true) :
    let y:=mount w x
    let t:=decideAt w.length
    let m:=target w.length
    (current w (signal w)).tape=[run y (t-1) (m-1)] ∧
    (current w (signal w+1)).tape=[run y t m] ∧
    (current w (finish w)).tape=(if run y t m then loop else []) ∧
    (CTS.halted (current w (finish w)) ↔ run y (t+1) (m-1)=true) ∧
    (Sound.alarmBit.eventually y ↔ run y t m=false) := by
  dsimp only
  rw [sentinel,(late g).2.2.1,run_add _ _ 1,(late g).2.2.2.1,arrives,singleton,after,
    (compile g).1,outcome,datum]
  cases Rail.odd w <;> simp [answer,cfg,CTS.halted,loop]

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
