import Rule30.CopperEchoMarker
import Rule30.CopperTrackWindow

/-! Two arrivals of the same live marker. The first pair and its complete regenerated data bank occupy real ranks together. The second pair is the next copy of the guard. -/
namespace Rule30.Copper.Echo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add)
open GuardFork (blocks zeros)
open Atlas (large span)
set_option maxRecDepth 4096
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
open Track (Fixture)
variable (p : Program) (w : Word) (a : Bool) (n : Nat)
def bodyTape := a::(zeros (span p-6)++encode (inner p w (n+1)).tape)
def tail := bodyTape p w a n++fresh p a
def path := a::false::(bodyTape p w a n++[false,true,!a])
def tryAt := index p w (n+1)+3

theorem actual :
    (current p w a (tryAt p w n)).tape=a::true::tail p w a n := by
  rw [tryAt,copied];rfl

theorem pathSize : (path p w a n).length=width (inner p w (n+1)) := by
  simp [path,bodyTape,zeros,size,width];have := large p;omega

theorem cross : tryAt p w n+(path p w a n).length=tryAt p w (n+1) := by
  rw [pathSize,tryAt,tryAt,show index p w (n+1+1)=index p w (n+1)+width (inner p w (n+1)) from rfl];omega

def rig : Fixture where
  prog := program p
  input := input p w a
  index := tryAt p w n
  path := path p w a n
  nonempty := by rw [pathSize,width];have := large p;omega
  a := a
  b := true
  rest := tail p w a (n+1)
  legal := liveAll p w a _
  head := by rw [cross];exact actual p w a (n+1)

theorem next : (rig p w a n).send=tryAt p w (n+1) := cross p w a n

theorem missed :
    let z := rig p w a n
    let c := z.sender
    let y := c.row (z.strobe z.index)
    parse c z.rawSize y z.index (a::true::tail p w a n)=true ∧
      y (c.tap (z.index+1))=a ∧ y (c.tap (z.index+2))=false := by
  let z := rig p w a n
  obtain ⟨h,g⟩ := z.firstBank
  rw [show (state z.prog z.input z.index).tape=a::true::tail p w a n
    from actual p w a n] at h
  let v := bodyTape p w a n++[false,true,!a]
  exact ⟨h,g [] (false::v) a rfl,g [a] v false rfl⟩

theorem retry :
    let z := rig p w a n
    let c := z.sender
    let y := c.row (z.strobe z.send)
    parse c z.rawSize y z.send (a::true::tail p w a (n+1))=true ∧
      y (c.tap (z.send+1))=a ∧ y (c.tap (z.send+2))=false :=
  (rig p w a n).joint

theorem approach :
    let z := rig p w a n
    (∀ t, 2*t<z.gap → Dart.Band (run z.seed (z.book+t)) (z.left+↑t) (z.right-↑t) a true) ∧
    z.early<z.time (z.index+1) ∧ z.time (z.index+1)≤z.tick := by
  let z := rig p w a n
  let v := bodyTape p w a n++[false,true,!a]
  exact ⟨z.meeting v rfl,z.window v (tail p w a n) rfl (actual p w a n)⟩

theorem regeneratedBank (u v : Word) (d : Bool)
    (e : encode (inner p w (n+1)).tape=u++d::v) :
    let z := rig p w a n
    let c := z.sender
    let y := c.row (z.strobe z.index)
    y (c.tap (index p w (n+1)+span p+1+u.length))=d := by
  let z := rig p w a n
  let x := a::false::a::(zeros (span p-6)++u)
  have g : z.path=x++d::(v++[false,true,!a]) := by
    change path p w a n=_
    simp [path,bodyTape,e,x]
  have h := (z.raw _ _ _ g).2
  have l : z.index+1+x.length=index p w (n+1)+span p+1+u.length := by
    have m : z.index=index p w (n+1)+3 := rfl
    simp [x,zeros];have := large p;omega
  rw [l] at h
  exact h

end Rule30.Copper.Echo
