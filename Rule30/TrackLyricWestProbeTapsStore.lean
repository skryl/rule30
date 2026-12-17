import Rule30.TrackLyricWestProbeTapsScout

/-! The writer, quotient return and westbound digit comparison. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1600

structure Store (p : CTS.Program) where
  active : Bool
  writer : Card p × Buffer p
  digit : Bool
  delivered : Bool
  high : Buffer p
  same : Bool

variable {p : CTS.Program}

def store (p : CTS.Program) (a g : Signal) (t x : Nat) : Store p :=
  ⟨east (returnAt a g) t x,writer p a g t x,(cache p a g t x).1,
    west a (returnAt a g) t x,highWire p a g t x,check (cache p a g) t x⟩
def writing (base : Bool) (prev : Axis) (left current : Scout p) (l : Store p) :=
  if base then (current.reply.1.card.getD (⟨0,p.positive⟩,false),flush p)
  else if prev.chip.tap then (l.writer.1,write l.writer.1 left.marks l.writer.2) else l.writer
def moveStore (base : Bool) (prev now : Axis) (left current : Scout p)
    (l c r : Store p) : Store p :=
  let b := send base current.reflected l.active
  let v := writing base prev left current l
  let u := if b then output v.2 else c.digit
  let h := if now.fence then b else r.delivered
  let k := if now.fence then write v.1 current.marks v.2 else r.high
  ⟨b,v,u,h,k,same base now.chip u && (now.fence || r.same)⟩

theorem advanceWriting (p : CTS.Program) (a g : Signal) (t x : Nat) :
    writing (decide (x=0)) (axis a t (x-1)) (scout p a g t (x-1))
      (scout p a g (t+1) x) (store p a g t (x-1))=writer p a g (t+1) x := by
  cases x with
  | zero => rw [writing,if_pos (by simp),writer,push];rfl
  | succ j =>
    rw [writing,if_neg (by simp),Nat.add_sub_cancel]
    conv => rhs;rw [writer,push]
    rfl

theorem relaunch (a g : Signal) (t x : Nat) :
    send (decide (x=0)) (west a g (t+1) x) (east (returnAt a g) t (x-1))=
      east (returnAt a g) (t+1) x := by
  cases x with
  | zero => exact advanceEast (returnAt a g) _ _
  | succ x =>
    rw [←advanceEast];rfl

theorem advanceStore (p : CTS.Program) (a g : Signal) (t x : Nat) :
    moveStore (decide (x=0)) (axis a t (x-1)) (axis a (t+1) x)
      (scout p a g t (x-1)) (scout p a g (t+1) x)
      (store p a g t (x-1)) (store p a g t x) (store p a g t (x+1))=store p a g (t+1) x := by
  rw [moveStore,advanceWriting]
  dsimp only [scout,store]
  rw [relaunch]
  rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
