import Rule30.CopperEchoPayload

/-! The wrapper never empties. Every guard on the low orbit uses the second high of 0110 to write another complete copy at the tail. -/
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
variable (p : Program) (w : Word) (a : Bool)

def input := batch (CTS.initial p w) true a
def start := CTS.initial (program p) (input p w a)
def current := state (program p) (input p w a)

def inner : Nat → Config p
  | 0 => CTS.initial p w
  | n+1 => turn (inner n)

def index : Nat → Nat
  | 0 => 0
  | n+1 => index n+width (inner p w n)

def steps : Nat → Nat
  | 0 => 0
  | n+1 => steps n+(inner p w n).tape.length

def pilot (n : Nat) := decide (n=0)

theorem transition (i j : Nat) :
    current p w a (i+j)=after (current p w a i) j := plus _ i j

theorem checkpoint (n : Nat) :
    current p w a (index p w n)=deck (inner p w n) (pilot n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [index,transition,ih,generation,inner]
    rfl

theorem execute (n : Nat) : inner p w n=state p w (steps p w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inner,turn,steps,show state p w (steps p w n+(inner p w n).tape.length)=
      after (state p w (steps p w n)) _ from plus _ _ _,ih]

theorem distinct (n : Nat) : index p w n+24≤index p w (n+1) := by
  rw [index,width];have := large p;omega

theorem many (n : Nat) : n≤index p w n := by
  induction n with
  | zero => omega
  | succ n ih => have := distinct p w n;omega

theorem liveAll (j : Nat) : live (program p) (input p w a) j := by
  intro i _ h
  have k := many p w i
  have z : halted (current p w a i) := h
  have y : halted (current p w a (index p w i)) := by
    rw [show index p w i=i+(index p w i-i) by omega,transition,Siren.freeze z]
    exact z
  rw [checkpoint] at y
  have f := widthEq (inner p w i) (pilot i) a
  rw [show (deck _ _ a).tape=[] from y,List.length_nil,width] at f
  have := large p;omega

theorem activeWrite (n : Nat) :
    current p w a (index p w n+2)=cfg p (24*(inner p w n).phase.val+2)
      ((!a)::a::rest p (pilot n) a (encode (inner p w n).tape)) := by
  rw [transition,checkpoint]
  exact two p _ _ a _

theorem copied (n : Nat) :
    current p w a (index p w n+3)=cfg p (24*(inner p w n).phase.val+3)
      (arm p (pilot n) a (encode (inner p w n).tape)) := by
  rw [transition,checkpoint]
  exact three p _ _ a _

theorem regenerated (n : Nat) :
    let j := index p w (n+1)+2
    let s := current p w false j
    s.tape=true::false::rest p false false (encode (inner p w (n+1)).tape) ∧
      (current p w false (j+1)).tape=s.tape.tail++label p false := by
  dsimp only
  rw [activeWrite,show index p w (n+1)+2+1=index p w (n+1)+3 from rfl,copied]
  exact ⟨rfl,rfl⟩

end Rule30.Copper.Echo
