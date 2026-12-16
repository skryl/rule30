import Rule30.QueueDialDepthTiming

/-! A length-only field edge. Separate lexical measurements place both disjoint masks, without first deciding which comes earlier. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000


def budget (u : Word) := pace u*2^(10*count u+3)
def offset (u : Word) := 1+delay u+budget u
def left (u : Word) := offset u+(Copper.Loom.measure u).1/10
def right (u : Word) := offset u+(Copper.Loom.measure u).2/10
def boundary (u : Word) := Flare.Mill.base (offset u+(u.length-9)/60)+43
def mask (u : Word) := Copper.Loom.line (left u) (right u)

theorem room (u : Word) : (9:Int)+34*↑(delay u)≤boundary u := by
  unfold boundary Flare.Mill.base offset;omega

theorem low (u : Word) (z : Int) (h : z<(9:Int)+34*↑(delay u)) : mask u z=Flare.bit (38+z) := by
  rw [mask,Copper.Loom.line,Copper.Loom.left,Copper.Loom.right,
    decide_eq_false (by unfold left Flare.Mill.base offset;omega),
    decide_eq_false (by unfold right Flare.Mill.base offset;omega),Bool.xor_false,Bool.xor_false]
  rfl

def map (u : Word) : Layout where
  p := bob
  w := loadXY u
  d := boundary u
  n := cycles u
  mask := mask u
  room := room u
  low := low u

def encode := Seal.encode map

theorem installed (u : Word) : encode.row u=(map u).board := Seal.encoded map u

theorem inverse (u : Word) : encode.row u=(map u).rewind := by
  rw [installed];symm
  apply Seal.Layout.inverse
  change pace u ∣ 143*(pace u*beat u)
  rw [Nat.mul_left_comm]
  exact Nat.dvd_mul_right _ _

theorem shapeXY (i j : Nat) :
    (joined i j).length=6*((tree (2*i)).length+(tree (2*j)).length)+9 := by
  rw [Copper.Loom.joined,ForwardLoom.Bobbin.Fifo.Depth.bitPrefix,
    ForwardLoom.Bobbin.Fifo.Depth.bitSuffix,List.length_append,List.length_append,
    List.length_append,Copper.Loom.tagLength,Copper.Loom.tagLength,
    show Copper.Loom.gap.length=5 from rfl,show ForwardLoom.Bobbin.Fifo.Depth.tail.length=4 from rfl]
  omega

theorem longer {i j : Nat} (h : i<j) : (tree (2*i)).length/10<(tree (2*j)).length/10 := by
  have a := (Copper.Loom.length (2*i)).1
  have b := (Copper.Loom.length (2*j)).1
  have e : 5^(2*i+1+2)≤5^(2*j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add _ _ 2,←a,←b,show 5^2=25 by decide] at e
  omega

theorem compare (i j : Nat) : left (joined i j)=right (joined i j) ↔ i=j := by
  rw [left,right,Copper.Loom.parsed]
  dsimp only
  constructor
  · intro e
    rcases Nat.lt_trichotomy i j with h|h|h
    · have := longer h;omega
    · exact h
    have := longer h;omega
  rintro rfl
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
