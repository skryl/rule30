import Rule30.QueueDialMirrorClock

/-! The input-dependent phase is on the physical west. The first block and widths only use the lengths. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

def hide (m : Bool) (v : Word) := v.map (fun b => b ^^ m)
theorem extent (m : Bool) (v : Word) : (hide m v).length=v.length := by simp [hide]

theorem decode (m : Bool) (v : Word) : hide m (hide m v)=v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change ((b ^^ m) ^^ m)::hide m (hide m v)=_
    rw [ih];cases b <;> cases m <;> rfl

variable (p : CTS.Program) (w : Word)
def scale := 2^base w
def rank (n : Nat) := base w+3*n
def age (n : Nat) := release (rank w n) (hide (mask w) (flow p w n))
def front (n : Nat) := 2^rank w n
def rear (n : Nat) := 2^(rank w n+3*(flow p w n).length)

def needed := base w+3*w.length+3*Retry.Sparse.largest p+10
def pad := 6*(1+needed p w/6)
theorem ample : needed p w≤pad p w := by unfold pad;omega

def install (p : CTS.Program) : Encoding :=
  {code 0 with start := fun v => seam v-↑(pad p v)}

def seed := (install p).row w
def stream := T (seed p w)

theorem uniform (v : Word) (e : w.length=v.length) :
    pad p w=pad p v ∧ scale w=scale v := by
  simp [pad,needed,base,scale,e]

theorem encoded (i : Int) : seed p w i=origin w (i+↑(pad p w)) := by
  rw [seed,origin,Encoding.row,Encoding.row]
  dsimp only [install,code]
  simp only [Int.natCast_zero,Int.sub_zero,
    show (i<seam w-↑(pad p w))=(i+↑(pad p w)<seam w) by apply propext;omega,
    show seam w-↑(pad p w)-i-1=seam w-(i+↑(pad p w))-1 by omega,
    show i-(seam w-↑(pad p w))=i+↑(pad p w)-seam w by omega]

theorem shifted (t : Nat) (i : Int) :
    run (seed p w) t i=run (origin w) t (i+↑(pad p w)) := by
  induction t generalizing i with
  | zero => exact encoded p w i
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1+↑(pad p w)=i+↑(pad p w)-1 by omega,
      show i+1+↑(pad p w)=i+↑(pad p w)+1 by omega]

theorem focus (d t : Nat) (l : block (pad p w) d≤t) (r : t<block (pad p w) (d+1)) :
    stream p w t=frame (origin w) t (-↑d) := by
  rw [block,←Nat.add_assoc] at r
  rw [stream,Penta.Path.trace,Penta.Path.site,Penta.Path.focus l r,shifted,frame]
  congr 1;omega


end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Mirror
