import Rule30.CopperPlug
import Rule30.CompassQueueFlareMillSocketClock
import Rule30.CompassQueueFlareBack
import Rule30.RayPeriod
import Rule30.CompassQueueBinaryPath

/-! Stage any sufficiently distant field while exposing a literal program and tape from tick zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open Flare.Mill.Socket (clock)
def width (p : CTS.Program) (w : Word) := (raw p).length+w.length
def radius (p : CTS.Program) (w : Word) := (width p w+1)/2
def order (p : CTS.Program) (w : Word) := (radius p w).log2+1+radius p w
def period (p : CTS.Program) (w : Word) := 2^order p w

structure Layout where
  p : CTS.Program
  w : Word
  d : Int
  n : Nat
  mask : Row
  room : (9:Int)+34*↑(143*n:Nat)≤d
  low : ∀z<(9:Int)+34*↑(143*n:Nat),mask z=Flare.bit (38+z)

namespace Layout
variable (q : Layout)
def delay := 143*q.n
def origin := q.d-↑q.delay
def bound := q.origin+↑(width q.p q.w)
def rail : Row := fun i => ((raw q.p++q.w)[(i-q.origin).toNat]?).getD false
def board := Copper.stitch q.rail (fun i => q.mask (i+↑q.delay)) q.origin q.delay
def stage := run q.board q.delay

theorem arrive (z : Int) (l : z<q.d) : run q.board q.delay z=q.mask z := by
  let i := z-↑q.delay
  have k : i+↑q.delay=z := by unfold i;omega
  have h : frame q.board q.delay i=q.mask (i+↑q.delay) :=
    Copper.lower _ _ _ _ _ (by unfold i origin;omega)
  rw [frame,k] at h
  exact h

theorem literal (i : Int) (l : q.origin≤i) : q.board i=q.rail i :=
  Copper.upper _ _ _ _ _ l

theorem ordered : 9≤q.origin := by
  have := q.room
  unfold origin delay;omega

theorem upper (i : Int) (l : q.bound≤i) : q.board i=false := by
  unfold bound width at l
  rw [literal _ _ (by omega),rail,List.getElem?_eq_none (by rw [List.length_append];omega)]
  rfl

theorem guard : Base q.board ((9:Int)+2*↑q.delay) ((47:Int)+2*↑q.delay) := by
  have a : Base q.stage ((9:Int)+34*↑q.delay) ((47:Int)+34*↑q.delay) := by
    intro i h
    rw [stage,q.arrive i (by have := q.room;unfold delay at h;omega),q.low i h]
    exact same (by omega)
  have b := Flare.Back.past a
  intro i l
  rw [b i (by omega)]
  exact same (by unfold delay;omega)

theorem west : Base q.board 9 47 := by
  intro i l
  rw [q.guard _ (by omega)]
  exact same (by omega)

theorem early (t : Nat) (l : t<q.delay) : run q.board t 2=Flare.Mill.Socket.clock t := by
  rw [q.guard.below _ _ (by omega),Flare.Mill.Socket.clock]
  exact same (by omega)

theorem stable (i : Int) (l : q.origin≤i) :
    frame q.board (period q.p q.w) i=q.board i := by
  have z := RayPeriod.blank q.upper (radius q.p q.w) ((radius q.p q.w).log2+1)
    Nat.lt_log2_self 0 i (by unfold bound radius;omega)
  rw [Nat.zero_add,Ruler.origin] at z
  exact z

end Layout

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Seal
