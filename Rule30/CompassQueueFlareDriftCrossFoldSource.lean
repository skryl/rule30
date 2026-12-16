import Rule30.CompassQueueFlareDriftCrossLastResult
import Rule30.CyclicScanHubMachine

/-! A whole sweep halves a string of 010 triples while the suffix regenerates. The original independently selectable pairs are consumed completely before the next pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Rule30.CyclicScan

def blocks : Nat → Word
  | 0 => []
  | m+1 => false::true::false::blocks m
def label : Word → Word
  | [] => []
  | a::w => false::a::label w
def weight (w : Word) := w.count true
def width (k : Nat) := 3*2^k
def tape (k : Nat) (w : Word) := blocks (2*width k) ++ label w
def layer (k n : Nat) := blocks (width k) ++ pairs n
def span (k n : Nat) : Nat := (layer k n).length

theorem scale (k : Nat) : width (k+1)=2*width k := by
  unfold width;rw [Nat.pow_succ,Nat.mul_left_comm 2, Nat.mul_comm 2]

theorem count (k : Nat) : (blocks k).length=3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [blocks,List.length_cons,ih];omega

theorem labelSize (w : Word) : (label w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [label,List.length_cons,ih];omega

theorem length (k : Nat) (w : Word) : (tape k w).length=6*width k+2*w.length := by
  rw [tape,List.length_append,count,labelSize];omega

theorem stepSize (k n : Nat) : span k n=3*width k+2*n := by
  rw [span,layer,List.length_append,count,Scan.pairs_length]

theorem split (a : Bool) (w : Word) : weight (a::w)=a.toNat+weight w := by
  cases a <;> simp [weight,List.count_cons,Nat.add_comm]

theorem half (n : Nat) : Pass false (blocks (2*n)) false (blocks n) := by
  induction n with
  | zero => exact emptyPass _
  | succ n ih =>
    have u : Pass false [false,true,false] true [false,true] :=
      (rotate 1).thenPass (bitPass false false)
    have v : Pass true [false,true,false] false [false] :=
      (collapse 1).thenPass (bitPass true false)
    rw [show 2*(n+1)=2*n+1+1 by omega]
    exact (u.thenPass v).thenPass ih

theorem select (w : Word) : Pass false (label w) false (pairs (weight w)) := by
  induction w with
  | nil => exact emptyPass _
  | cons a w ih =>
    rw [split,←pairsJoin]
    have h : Pass false [false,a] false (pairs a.toNat) := by
      cases a
      · exact removeEven false 1
      exact rotate 1
    exact h.thenPass ih

theorem first (k : Nat) (w : Word) :
    Pass false (tape k w) false (layer k (weight w)) :=
  (half (width k)).thenPass (select w)

theorem again (k n : Nat) :
    Pass false (layer (k+1) n) false (layer k n) := by
  rw [layer,scale]
  exact (half (width k)).thenPass (rotate n)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
