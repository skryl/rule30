import Rule30.CompassQueueFlareDriftPin

/-! Arbitrary write, read and restore choices leave the stationary oscillator running forever. The recurrence allows only ordinary Rule 30 steps and the declared pin actions. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

def command (f : Nat → Bool) (t : Nat) (x : Row) : Row :=
  if t%286<2 then act x (597+↑t) (f (t/286)) else x
def stream (f : Nat → Bool) (t : Nat) :=
  if t%286=0 then pair (t/286) (f (t/286)) else run bare t

variable (f : Nat → Bool)

theorem initial : stream f 0=command f 0 bare := rfl

theorem starts (n : Nat) : stream f (lap n)=pair n (f n) := by
  rw [stream,if_pos (by unfold lap;omega),show lap n/286=n by unfold lap;omega]

theorem next (t : Nat) : stream f (t+1)=command f (t+1) (Rule30.step (stream f t)) := by
  by_cases h : t%286=0
  · have e : t=lap (t/286) := by unfold lap;omega
    have u : run bare t=bare := by rw [e,periodic]
    rw [stream,if_neg (by omega),run,u,starts' f h,command,if_pos (by omega),
      show (t+1)/286=t/286 by omega,show (597:Int)+↑(t+1:Nat)=rail (t/286)+1 by unfold rail lap;omega]
    exact (restored (t/286) (f (t/286))).symm
  rw [stream,stream,if_neg h,←run,command]
  by_cases e : (t+1)%286=0
  · have u : run bare (t+1)=bare := by
      rw [show t+1=lap ((t+1)/286) by unfold lap;omega,periodic]
    rw [if_pos e,if_pos (by omega),u,
      show (597:Int)+↑(t+1:Nat)=rail ((t+1)/286)+0 by unfold rail lap;omega,Int.add_zero]
    rfl
  rw [if_neg e,if_neg (by omega)]
where
  starts' (g : Nat → Bool) {u : Nat} (v : u%286=0) : stream g u=pair (u/286) (g (u/286)) :=
    if_pos v

theorem memory (n : Nat) :
    stream f (lap n) (rail n)=f n ∧
    Rule30.step (stream f (lap n)) (rail n+1)=(!(f n)) ∧
    view (stream f (lap n)) (rail n)=Duet.start false (f n) ∧
    view (Rule30.step (stream f (lap n))) (rail n+1)=Duet.singleton (f n) ∧
    view (stream f (lap n+1)) (rail n+1)=Duet.singleton true := by
  rw [next,starts]
  rw [command,if_pos (by unfold lap;omega),show (lap n+1)/286=n by unfold lap;omega,
    show (597:Int)+↑(lap n+1:Nat)=rail n+1 by unfold rail;omega]
  exact payload n (f n)

theorem silent : Quiet (fun t => stream f t 2) := by
  intro t
  change stream f t 2=clock t
  rw [stream]
  split
  · rename_i e
    rw [write,literal,if_neg (by unfold rail lap;omega),if_neg (by unfold rail lap;omega)]
    have w : run bare t=bare := by rw [show t=lap (t/286) by unfold lap;omega,periodic]
    rw [←w];exact Mill.Socket.neutral t
  exact Mill.Socket.neutral t

theorem unassisted (t : Nat) : stream (fun _ => true) t=run bare t := by
  rw [stream]
  split
  · rename_i e
    change bare=run bare t
    rw [show t=lap (t/286) by unfold lap;omega,periodic]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift
