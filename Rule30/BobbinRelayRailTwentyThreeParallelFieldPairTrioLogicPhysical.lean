import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The formula is evaluated on one ordinary orbit on a finite
patch between blank backgrounds. Both the sample time and the
bounds of the patch depend only on two list lengths.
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

def control (outer : Bool) : Tape := fun j => if j=0 then outer else false
def init (s : Tape) := Machine.Fixed.supply 1 false s
def raw (outer : Bool) (f : Formula α) (a : α → Bool) := init (script outer a f (control outer))
def port (f : Formula α) := 72+rays f
def time (_outer : Bool) (f : Formula α) := 33+96*f.flatten.length+120*f.length
def offset (f : Formula α) := 39+48*f.flatten.length+66*f.length
def image (outer : Bool) (f : Formula α) (a : α → Bool) :=
  Rec.concat (steps (raw outer f a) 8) (port f+1) empty
def seed (outer : Bool) (f : Formula α) (a : α → Bool) : Row :=
  fun z => RingScan.row (image outer f a) (z-↑(offset f))

theorem initRun (s : Tape) : Running (init s) 72 3 false ∧ drop (init s) 72=s :=
  Machine.Fixed.start 1 false s

theorem placement (outer : Bool) (f : Formula α) :
    port f=time outer f+offset f := by unfold port time offset rays;omega

theorem costs (outer : Bool) (f : Formula α) :
    time outer f≤33+120*size f ∧ port f+1≤73+186*size f ∧ offset f≤39+66*size f := by
  unfold time port rays size offset
  omega

theorem finite (outer : Bool) (f : Formula α) (a : α → Bool) (z : Int)
    (l : z< -↑(time outer f) ∨ ↑(offset f)<z) : seed outer f a z=false := by
  have e := placement outer f
  rw [seed,RingScan.row]
  split
  · rfl
  rw [image,Rec.concat,if_neg (by omega)];rfl

theorem direct (outer : Bool) (f : Formula α) (a : α → Bool) :
    steps (raw outer f a) (8+time outer f) (port f)=eval outer f a := by
  obtain ⟨p,d⟩ := initRun (script outer a f (control outer))
  obtain ⟨q,t⟩ := transmit (compute outer a f) (by decide) p d
  rw [←Nat.add_assoc 3] at q
  have u : init (script outer a f (control outer)) (72+rays f)=outer := congrFun t 0
  have g := output q
  rw [u,meaning] at g
  rw [show 8+time outer f=12*(3+extra f)+5 by unfold time extra;omega]
  exact g

private theorem moved (y : Row) (s z : Int) (t : Nat) :
    Rule30.run (fun j => y (j-s)) t z=Rule30.run y t (z-s) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show z-1-s=z-s-1 by omega,show z+1-s=z-s+1 by omega]

theorem correct (outer : Bool) (f : Formula α) (a : α → Bool) :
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

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
