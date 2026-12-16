import Rule30.CouplerDartSignal
import Rule30.CopperDartHeader

/-! Common geometry for generated operands. The two possible odd strides
synchronize the source commands. Above the enable pin all inputs already
agree in the initial row. -/
namespace Rule30.Coupler.FixedPair
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age parse Move)
open Queue.Tower.Sentry.Canal
open Copper
open Copper.Dart (Ray Socket distance lane Ready flight placement sample latency)
open Duo (active negative)
open Ruler (frame)
open Repetition
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Flag (program detected)
open Fuse (input count epoch strobe current payload)
set_option maxRecDepth 4096

variable (n : Nat) (a b : Bool)

def rig := Dart.layout true n true
def start := seed (rig n) a b
def tick := (rig n).time
def head := Dart.header true n true true
def date := (rig n).alarm true
def emitted := (rig n).contact true+latency ((rig n).g true)

theorem together : Dart.tick true n b=tick n :=
  (Dart.together n b).trans (Dart.together n true).symm

theorem launched : Dart.time true n a b (count n)=tick n :=
  (Dart.launched true n a b).trans (together n b)

theorem literal : Top (start n a b) (head n) Flag.raw := by
  intro j
  have q := Dart.below (count n)
  have z : head n=(rig n).upper true+12-Dart.edge (count n)-↑(rig n).time := rfl
  rw [start,common _ _ _ _ (by omega)]
  exact Dart.literal true n true true j

def unit : Clock where
  x := start n a b
  d := head n
  P := 128
  E := age 0 (input n a b)
  B j := Copper.locate (start n a b) (head n) 0 (128*2^j)
  H := Flag.topReturn (literal n a b)
  L j := Copper.found (source (rig n) a b)
    (Int.le_of_lt (Dart.strict true n true true)) (Flag.dyad j)

def scaled (c : Clock) (r : Nat) (m : r%2=1) : Clock where
  x := c.x
  d := c.d
  P := c.P*r
  E := c.E
  B := c.distance
  H i l := by
    have h : Returns c.x c.d c.P := c.H
    have t := h.repeatAt r 0 i l
    rwa [Nat.add_zero,Ruler.origin] at t
  L j := by
    rw [Nat.mul_comm c.P,Nat.mul_assoc]
    exact (Fuse.oddChange (c.change j) m).1

def sender := scaled (unit n a b) (5*Dart.factor true n b) (Dart.odd true n b)

theorem table : Queue.Binary.Loaded (sender n a b) program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show (Queue.Fast.raw program).length=18 by decide]
  have r : (List.ofFn fun i : Fin 18 => Flag.raw.testBit i.val)=Queue.Fast.raw program := by decide
  apply Eq.trans _ r
  apply congrArg List.ofFn
  funext i
  dsimp only [sender,scaled,unit]
  exact literal n a b i.val

theorem position {i : Int} {j : Nat}
    (h : Rightmost (frame (target (rig n) a b) (128*2^j)) (target (rig n) a b) i) :
    (sender n a b).tap j+↑(tick n)=i := by
  have x : (sender n a b).x=start n a b := by simp only [sender,scaled,unit]
  have P : (sender n a b).P=128*(5*Dart.factor true n b) := by simp only [sender,scaled,unit]
  have f := ((sender n a b).change j).after (tick n)
  rw [Clock.row,x,P,start,tick,Fuse.shifted,installed,Nat.mul_comm 128,Nat.mul_assoc] at f
  exact f.unique (Fuse.oddChange h (Dart.odd true n b))

theorem upper :
    (sender n a b).tap (count n+1)+↑(tick n)=(rig n).upper true :=
  position n a b (first (rig n) a b)

theorem lower (e : (rig n).g a=(rig n).g true) :
    (sender n a b).tap (count n+2)+↑(tick n)=(rig n).lower true := by
  apply position n a b
  rw [Nat.pow_succ 2 (count n+1),←Nat.mul_assoc,Nat.mul_two]
  exact second (rig n) a b e

theorem close (h : (rig n).g true≤2) :
    (sender n a b).tap (count n+2)+↑(tick n)=(rig n).lower true := by
  apply lower n a b
  exact (commonNear (rig n).c true a (by change (128*2^(count n+1))%2=0;omega) h).symm

end Rule30.Coupler.FixedPair
