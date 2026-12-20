import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicDeepProgram

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One physical output at a fixed tick for an arbitrary depth-three circuit.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Deep

def raw (outer : Bool) (f : Circuit α) (a : α → Bool) := init (script outer a f (control outer))
def port (f : Circuit α) := 72+(14+(rays f+42))
def time (_outer : Bool) (f : Circuit α) := 69+192*f.flatten.flatten.length+72*f.flatten.length+120*f.length
def offset (f : Circuit α) := 59+98*f.flatten.flatten.length+32*f.flatten.length+66*f.length
def image (outer : Bool) (f : Circuit α) (a : α → Bool) :=
  Rec.concat (steps (raw outer f a) 8) (port f+1) empty
def seed (outer : Bool) (f : Circuit α) (a : α → Bool) : Row :=
  fun z => RingScan.row (image outer f a) (z-↑(offset f))

def size (f : Circuit α) := f.length+f.flatten.length+f.flatten.flatten.length

theorem placement (outer : Bool) (f : Circuit α) :
    port f=time outer f+offset f := by unfold port time offset rays lengthTerm;omega

theorem costs (outer : Bool) (f : Circuit α) :
    time outer f≤69+192*size f ∧ port f+1≤129+290*size f ∧ offset f≤59+98*size f := by
  unfold time port rays lengthTerm size offset
  omega

theorem finite (outer : Bool) (f : Circuit α) (a : α → Bool) (z : Int)
    (l : z< -↑(time outer f) ∨ ↑(offset f)<z) : seed outer f a z=false := by
  have e := placement outer f
  rw [seed,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_neg (by omega)];rfl

theorem direct (outer : Bool) (f : Circuit α) (a : α → Bool) :
    steps (raw outer f a) (8+time outer f) (port f)=eval outer f a := by
  obtain ⟨p,d⟩ := initRun (script outer a f (control outer))
  obtain ⟨q,t⟩ := transmit (compute outer a f) (by decide) p d
  rw [show 3+(1+(extra f+failures outer a f+2))=6+extra f+failures outer a f by omega] at q
  have u : init (script outer a f (control outer)) (72+(14+(rays f+42)))=outer := congrFun t 0
  have g := output q
  rw [u,meaning] at g
  rw [show 8+time outer f=12*(6+extra f)+5 by unfold time extra priceTerm;omega]
  exact g

private theorem moved (y : Row) (s z : Int) (t : Nat) :
    Rule30.run (fun j => y (j-s)) t z=Rule30.run y t (z-s) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show z-1-s=z-s-1 by omega,show z+1-s=z-s+1 by omega]

theorem correct (outer : Bool) (f : Circuit α) (a : α → Bool) :
    Rule30.run (seed outer f a) (time outer f) 0=eval outer f a := by
  have e := placement outer f
  have h : ∀j<port f+1,image outer f a j=steps (raw outer f a) 8 j :=
    fun _ l => if_pos l
  have q := Machine.Fixed.tickSame h (time outer f) (port f) (by omega)
  rw [←steps_add,direct] at q
  unfold seed
  rw [moved,show (0-↑(offset f):Int)=↑(time outer f)-↑(port f) by omega]
  have g := congrFun (run_eq (image outer f a) (time outer f)) (port f)
  simpa only [atTime,Cascade.frame,Int.zero_add,q] using g

end Deep

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
