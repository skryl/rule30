import Rule30.TrackLyricWestProbeTapsAxis

/-! The forward scan and reverse response as a single update. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 1500

structure Scout (p : CTS.Program) where
  active : Bool
  wind : Wind p
  token : Token p
  reflected : Bool
  reply : Back p × Pair
  marks : Pair

variable {p : CTS.Program}

def scout (p : CTS.Program) (a g : Signal) (t x : Nat) : Scout p :=
  ⟨east g t x,front p t x,copy p g t x,west a g t x,search p a g t x,paint p a g t x⟩
def leftWind (base : Bool) (prev : Axis) (l : Scout p) :=
  if base then begin p
  else if prev.chip.tap then (issue l.wind prev.chip.digit).1 else l.wind
def moveScout (base input : Bool) (prev now : Axis) (l c r : Scout p) : Scout p :=
  let w := send base input l.active
  let b := leftWind base prev l
  let z := if w then (issue b now.chip.digit).2 else c.token
  let y := if now.fence then w else r.reflected
  let v := if now.fence then (returning p,blank) else
    if now.chip.tap then turn z r.reply.1 else r.reply
  ⟨w,b,z,y,v,if y then v.2 else c.marks⟩

theorem advanceWind (p : CTS.Program) (a g : Signal) (t x : Nat) :
    leftWind (decide (x=0)) (axis a t (x-1)) (scout p a g t (x-1))=
      front p (t+1) x := by
  cases x with
  | zero => rw [leftWind,if_pos (by simp),front,push]
  | succ j =>
    rw [leftWind,if_neg (by simp),Nat.add_sub_cancel]
    conv => rhs;rw [front,push]
    rfl

theorem advanceScout (p : CTS.Program) (a g : Signal) (t x : Nat) :
    moveScout (decide (x=0)) (g (t+1)) (axis a t (x-1)) (axis a (t+1) x)
      (scout p a g t (x-1)) (scout p a g t x) (scout p a g t (x+1))=scout p a g (t+1) x := by
  rw [moveScout,advanceWind]
  dsimp only [scout]
  rw [advanceEast]
  rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
