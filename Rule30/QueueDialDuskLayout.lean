import Rule30.QueueDialDuskSeed

/-! Use a repeating mask on slots zero and one of each triple. The path and block sizes are independent of the mask. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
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

def part (m : Bool) (j : Nat) := if j%3=2 then false else m
def veil (m : Bool) : Nat → Word → Word
  | _,[] => []
  | j,b::v => (b ^^ part m j)::veil m (j+1) v

theorem length (m : Bool) (j : Nat) (v : Word) : (veil m j v).length=v.length := by
  induction v generalizing j <;> simp_all only [veil,List.length_cons]

theorem rotate (m : Bool) (v : Word) (i j : Nat) (e : i%3=j%3) : veil m i v=veil m j v := by
  induction v generalizing i j with
  | nil => rfl
  | cons b v ih => rw [veil,veil,part,part,e,ih (i+1) (j+1) (by omega)]

theorem append (m : Bool) (i : Nat) (u v : Word) :
    veil m i (u++v)=veil m i u++veil m (i+u.length) v := by
  induction u generalizing i with
  | nil => rfl
  | cons b u ih =>
    rw [List.cons_append,veil,veil,List.cons_append,ih,List.length_cons,
      show i+1+u.length=i+(u.length+1) by omega]

variable (p : CTS.Program) (w : Word)
def scale := 2^base w
def rank (n : Nat) := base w+3*n
def age (n : Nat) := release (rank w n) (veil (mask w) n (flow p w n))
def front (n : Nat) := 2^rank w n
def rear (n : Nat) := 2^(rank w n+3*(flow p w n).length)

def needed := base w+3*w.length+3*Retry.Sparse.largest p+10
def pad := 12*(1+needed p w/12)
theorem ample : needed p w≤pad p w := by unfold pad;omega

def install (p : CTS.Program) : Encoding :=
  {code with start := fun v => code.start v-↑(pad p v)}

def seed := (install p).row w
def stream := T (seed p w)

theorem uniform (v : Word) (e : w.length=v.length) :
    pad p w=pad p v ∧ scale w=scale v := by
  simp [pad,needed,base,scale,e]

theorem encoded (i : Int) : seed p w i=origin w (i+↑(pad p w)) := by
  rw [seed,←produced,Encoding.row,Encoding.row]
  dsimp only [install]
  simp only [show (i<code.start w-↑(pad p w))=(i+↑(pad p w)<code.start w) by apply propext;omega,
    show code.start w-↑(pad p w)-i-1=code.start w-(i+↑(pad p w))-1 by omega,
    show i-(code.start w-↑(pad p w))=i+↑(pad p w)-code.start w by omega]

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



end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
