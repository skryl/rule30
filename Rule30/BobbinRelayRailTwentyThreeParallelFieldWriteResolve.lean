import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallySigned

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Generate a pending operand from the entire value 2i+c. The
two polarities share the same continuation. Each has a 19-site
head followed by a common 118-site receiver. The generated cell
occurs at offset two after six ordinary ticks.
-/

namespace Field.Write.Resolve
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}


def test (pol c z : Bool) := if pol then z && !c else !(z && !c)
def bit (pol : Bool) (i : Nat) (c : Bool) := test pol c (i==0)
def key (pol : Bool) : Nat := if pol then 0x763d0 else 0x3a34
def prior (pol : Bool) := (digits (if pol then "201220" else "001220")).reverse
def next := (digits "12").reverse
def finish := parse "00010000"
def receiver (s : Tape) := Repeat.unscan next (prefixTape finish (reserve 7 s))
def load (pol : Bool) (s : Tape) :=
  Rec.concat (key pol).testBit 19 (Repeat.unscan (prior pol) (receiver s))
def present (b : Bool) : Nat := if b then 0xd29b else 0xd29a

theorem mode (pol : Bool) (i : Nat) (c : Bool) :
    bit pol i c=if pol then (2*i+c.toNat==0) else !(2*i+c.toNat==0) := by
  apply Bool.eq_iff_iff.mpr
  cases pol <;> cases c <;> simp [bit,test] <;> omega

def rest (c z : Bool) :=
  digits (if z then (if c then "21212002" else "2121212") else "2120200")

def lead (c z : Bool) := (digits (if z && !c then "021200" else "021201")).reverse

def marker (b : Bool) := digits (if b then "2020021220021" else "20200212200122")

theorem beginning (c z : Bool) :
    examine 0 0 [] (firstTrace c z) ((lead c z).reverse++rest c z)=true := by
  cases c <;> cases z <;> decide +kernel

theorem emitted (c z b : Bool) :
    examine 15 (present b) [] (rest c z) (next.reverse++marker b)=true := by
  cases c <;> cases z <;> cases b <;> decide +kernel

theorem inlet (hn : 2≤n) (h : Future x n (firstTrace c z))
    (p : drop x n=load pol s) : Future (steps x 6) (n+2) (rest c z) := by
  rw [load] at p
  obtain ⟨w,_⟩ := Stage.unpack p
  have v : Window x n (0+2) (0:Nat).testBit := by
    intro j l
    rw [w j (by omega)]
    have a (r : Fin 2) (b : Bool) : (key b).testBit r.val=(0:Nat).testBit r.val := by
      decide +revert +kernel
    exact a ⟨j,l⟩ pol
  have a := beginning c z
  have l : 4≤(firstTrace c z).length := by cases c <;> cases z <;> decide
  rw [past_irrelevant l _ _ _ (trace x n 4)] at a
  have g := (Live.split (examine_ok (l:=0) hn v rfl h a)).2
  rw [show (lead c z).length=6 by cases c <;> cases z <;> rfl] at g
  exact g

end Field.Write.Resolve

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
