import Rule30.TrackLyricWestProbeTapsPort

/-! Package the timer as a synchronous finite circuit. First,
the clock, the outward anchor and the right-end latch. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1550

structure Axis where
  mirror : History Bool
  chip : Chip
  anchor : Bool
  fence : Bool

def delay (x t : Nat) := history false (Relay.mirror x) t
def axis (a : Signal) (t x : Nat) : Axis :=
  ⟨delay x t,array t x,east a t x,stop a t x⟩
def send (base value left : Bool) := if base then value else left
def rotor (base : Bool) (l c : History Bool) :=
  Grid.shift (if base then false else l.two) c
def ripple (base : Bool) (m : History Bool) (l c : Chip) :=
  if base then plus c true else gate c l.output m.now
def moveAxis (base input : Bool) (l c : Axis) : Axis :=
  let m := rotor base l.mirror c.mirror
  let r := ripple base m l.chip c.chip
  let b := send base input l.anchor
  ⟨m,r,b,if b then endBit r else c.fence⟩

theorem advanceDelay (t x : Nat) :
    rotor (decide (x=0)) (delay (x-1) t) (delay x t)=delay x (t+1) := by
  cases x with
  | zero => simp [rotor,delay,history,Relay.mirror]
  | succ j =>
    rw [rotor,if_neg (by simp),Nat.add_sub_cancel,delay,Grid.two,delay,delay,history,Relay.mirror]
    split
    · rw [decide_eq_true (by omega),Bool.true_and,show t+1-3=t-2 by omega]
    rw [decide_eq_false (by omega)];rfl

theorem advanceChip (t x : Nat) :
    ripple (decide (x=0)) (delay x (t+1)) (array t (x-1)) (array t x)=
      array (t+1) x := by
  cases x with
  | zero => exact (root t).symm
  | succ j =>
    rw [ripple,if_neg (by simp),Nat.add_sub_cancel,delay,Grid.current]
    exact (forward _ _).symm

theorem advanceEast (a : Signal) (t x : Nat) :
    send (decide (x=0)) (a (t+1)) (east a t (x-1))=east a (t+1) x := by
  cases x with
  | zero => rw [send,if_pos (by simp),east,push]
  | succ j => rw [send,if_neg (by simp),Nat.add_sub_cancel,east,push]

theorem advanceAxis (a : Signal) (t x : Nat) :
    moveAxis (decide (x=0)) (a (t+1)) (axis a t (x-1)) (axis a t x)=axis a (t+1) x := by
  dsimp only [moveAxis,axis]
  rw [advanceDelay,advanceChip,advanceEast]
  rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
