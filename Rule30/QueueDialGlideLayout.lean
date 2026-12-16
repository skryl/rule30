import Rule30.QueueDialCoastResult
import Rule30.PentaPathWindow

/-! One preassigned physical path for all inputs and tables. Move the literal patch west by a static size allowance. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Gauge (rail root)
local notation "H" => Gauge.front
local notation "W" => Gauge.rear
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def block (z d : Nat) := B (z+d)
def delay (z d : Nat) := block z (d+1)-block z d

theorem grows (z d : Nat) : block z d<block z (d+1) :=
  Penta.Path.grows (show z+d<z+(d+1) by omega)

theorem doubled (z d : Nat) : 2*block z d≤block z (d+1) := by
  rw [block,block,←Nat.add_assoc]
  exact Penta.Path.double _

variable (p : CTS.Program) (w : Word)

def needed := Bearing.level p w+3*w.length+3*Retry.Sparse.largest p+10
def pad := 143*(1+needed p w/143)

theorem ample : needed p w≤pad p w := by unfold pad;omega

def code (p : CTS.Program) : Encoding where
  left := (Bearing.code p).left
  right := (Bearing.code p).right
  start w := -↑(pad p w)
  data := (Bearing.code p).data

def seed := (code p).row w
def stream := T (seed p w)

theorem uniform (v : Word) (e : w.length=v.length) : pad p w=pad p v := by
  simp only [pad,needed,Cursor.starts,Cursor.initial,e]

theorem encoded (i : Int) : seed p w i=(Bearing.code p).row w (i+↑(pad p w)) := by
  rw [seed,Encoding.row,Encoding.row]
  dsimp only [code,Bearing.code]
  simp only [show (i< -↑(pad p w))=(i+↑(pad p w)<0) by apply propext;omega,
    show -↑(pad p w)-i-1=0-(i+↑(pad p w))-1 by omega,
    show i- -↑(pad p w)=i+↑(pad p w)-0 by omega]

theorem shifted (t : Nat) (i : Int) :
    run (seed p w) t i=run ((Bearing.code p).row w) t (i+↑(pad p w)) := by
  induction t generalizing i with
  | zero => exact encoded p w i
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show i-1+↑(pad p w)=i+↑(pad p w)-1 by omega,
      show i+1+↑(pad p w)=i+↑(pad p w)+1 by omega]

theorem focus (d t : Nat) (l : block (pad p w) d≤t) (r : t<block (pad p w) (d+1)) :
    stream p w t=frame ((Bearing.code p).row w) t (-↑d) := by
  rw [block,←Nat.add_assoc] at r
  rw [stream,Penta.Path.trace,Penta.Path.site,Penta.Path.focus l r,shifted,frame]
  congr 1;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glide
