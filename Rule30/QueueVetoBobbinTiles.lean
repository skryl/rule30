import Rule30.QueueVetoWindowResult
import Rule30.ForwardLoomBobbinBits

/-! A third-generation head test for the fixed Bobbin program.
Every bit is supplied by literal X/Y records. No output or launch
date enters the source substitution. -/
namespace Rule30.QueueVeto.Bobbin
open ForwardLoom.Bobbin (X Y copies zeros)
open ForwardLoom.Bobbin.Fifo (scan children phase sweep printed load)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Parity (total odd)
open Window (parity invert)
set_option maxRecDepth 8192

abbrev program := ForwardLoom.Bobbin.source
def item (b : Bool) : Word :=
  if b then false::List.replicate 5 true++zeros 4 else zeros 10
def bundle (w : Word) := w.flatMap item
def firstHalf : Word := true::zeros 15
def secondHalf : Word := zeros 5++true::zeros 10
def test (b : Bool) := if b then secondHalf else firstHalf
def tests (n : Nat) := copies (firstHalf++secondHalf) (n+1)

def pair (b : Bool) : Word := [b,!b]
def save (w : Word) := w.flatMap pair
def filler (n : Nat) := zeros (199*n+84)
def records (w : Word) := bundle (invert w)++tests w.length++
  bundle w++save w++filler w.length
def input (w : Word) := load (records w)
def current (w : Word) := state program (input w)
def count (n : Nat) := 253*n+116
def second (n : Nat) := 10*count n+1
def index (n : Nat) := second n+(30*n+1)
def width (n : Nat) := 5*n+2
def extent (n : Nat) := 260*n+123

theorem zeroLength (n : Nat) : (zeros n).length=n := by
  rw [zeros,ForwardLoom.Bobbin.copies.length];simp

theorem positions (w : Word) : (bundle w).length=10*w.length ∧
    (save w).length=2*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [show bundle (b::w)=item b++bundle w from rfl,
      show save (b::w)=pair b++save w from rfl,List.length_append,List.length_append,ih.1,ih.2,
      show (item b).length=10 by cases b <;> rfl,show (pair b).length=2 from rfl,
      List.length_cons]
    omega

theorem sizes (w : Word) : (records w).length=count w.length ∧
    (input w).length=5*count w.length+1 := by
  have z : (records w).length=count w.length := by
    rw [records,List.length_append,List.length_append,List.length_append,List.length_append,
      (positions w).1,(positions w).2,(positions (invert w)).1,tests,
      ForwardLoom.Bobbin.copies.length,show (firstHalf++secondHalf).length=32 from rfl,
      filler,zeroLength,invert,List.length_map,count]
    omega
  exact ⟨z,by rw [input,ForwardLoom.Bobbin.Fifo.load.length,z]⟩

theorem receipt (w : Word) :
    (current w (second w.length)).tape=printed (records w) := by
  have z := ForwardLoom.Bobbin.Fifo.printedAt (records w)
  rw [(sizes w).1] at z
  exact z

theorem concatenate (u v : Word) : printed (u++v)=printed u++printed v :=
  List.flatMap_append

theorem printedZeros (n : Nat) : printed (zeros n)=zeros n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (false::·) ih

theorem lengths (w : Word) : (printed (bundle w)).length=10*w.length+20*total w ∧
    (printed (save w)).length=6*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [show bundle (b::w)=item b++bundle w from rfl,
      show save (b::w)=pair b++save w from rfl,concatenate,concatenate,
      List.length_append,List.length_append,ih.1,ih.2,total,List.length_cons,
      show (printed (item b)).length=10+20*b.toNat by cases b <;> rfl,
      show (printed (pair b)).length=6 by cases b <;> rfl]
    omega

end Rule30.QueueVeto.Bobbin
