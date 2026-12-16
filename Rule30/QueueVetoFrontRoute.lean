import Rule30.QueueVetoFrontLoad

/-! Two placements. The first does not even locate the moving
head tap during preparation. The second takes the contact from
that very tap, so an edit at the genuine read reverses it. -/
namespace Rule30.QueueVeto.Frontier
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)

structure Plan (w : Word) (b : Bool) where
  ray : Int
  tick : Nat
  below : ray≤pin w b
  limited : tick<links w.length
  afterRead : activation w b<tick
  afterStop : bit w b=false → time w b (command w.length+1)<tick
  output : frame (stage w b) tick ray=bit w b

def Route := ∀ (w : Word) (b : Bool), Plan w b
def flight (n : Nat) := 4*half n
def cut (n : Nat) : Int := -2*↑(flight n)

variable (w : Word) (b : Bool)

theorem fixedRead : activation w b<base w b+flight w.length := by
  have z : 0<half w.length := Nat.two_pow_pos _
  rw [alternatives,flight]
  split <;> omega

theorem fixedStop (h : bit w b=false) :
    time w b (command w.length+1)<base w b+flight w.length := by
  have z : (current w b (command w.length+1)).tape=[] := drain w b h
  change age _ (current w b (command w.length+1)).tape-entry w b<_
  rw [z,age,Nat.pow_succ',←power,show body []=0 from rfl,flight,twice]
  have := startCost w b
  have := (initialCost w b).1
  omega

theorem fixedSignal : frame (stage w b) (base w b+flight w.length) (cut w.length)=bit w b := by
  have z : 0<half w.length := Nat.two_pow_pos _
  have g : cut w.length<0 := by unfold cut flight;omega
  rw [base,Nat.add_assoc,Ruler.add,installed,Ruler.add,←pulse]
  have e := carried w b _ g
  rwa [show reach (cut w.length)=flight w.length by unfold reach cut;omega] at e

def fixed : Route := fun w b =>
  { ray := cut w.length
    tick := base w b+flight w.length
    below := by have := near w b;unfold cut flight;omega
    limited := by have := before w b;unfold date at this;unfold flight;omega
    afterRead := fixedRead w b
    afterStop := fixedStop w b
    output := fixedSignal w b }

def direct : Route := fun w b =>
  { ray := pin w b
    tick := date w b
    below := Int.le_refl _
    limited := before w b
    afterRead := earlier w b
    afterStop := drained w b
    output := delivered w b (fun _ _ => rfl) }

theorem blind :
    (fixed w b).ray= -16*↑(power w.length) ∧
    entry w b+(fixed w b).tick=15*power w.length := by
  change cut w.length= _ ∧ entry w b+(base w b+flight w.length)=_
  rw [cut,flight,twice]
  have := startCost w b
  omega

end Rule30.QueueVeto.Frontier
