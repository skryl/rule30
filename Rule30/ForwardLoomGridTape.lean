import Rule30.ForwardLoomGridMatch

/-! Independent raw operands. The first selects the prefix and two
outer runs. The second selects a middle word of fixed length. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (U V group groupSize join)
open Cadence (Flags writes pad)

def scale (n : Nat) := 2^(3*n)
def size (n : Nat) := 248*scale n
def readSize (N : Nat) := (N/248).log2/3
def index (n i : Nat) := 480*scale n+12*scale i-12
def count (n i : Nat) := 8*scale n-scale i
def occur (n i : Nat) := 4*scale n+2*scale i
def flags (n i : Nat) : Flags :=
  List.replicate (occur n i) (false,false,true)++
    List.replicate (count n i-occur n i) (false,false,false)
def pre (n i : Nat) := pad (flags n i)
def lead (n i : Nat) := group true (16*scale n-2*scale i)
def edge (n i : Nat) := pre n i++lead n i
def base (n i : Nat) := 4*count n i
def span (n i : Nat) := base n i+2*(16*scale n-2*scale i)
def center (n r : Nat) :=
  group true (2*r)++(group false (16*scale n-4*r)++
    (group true (32*scale n+4*r)++(group false (16*scale n+2*r)++group true (16*scale n-4*r))))
def core (n j : Nat) := center n (scale j)
def endRun (n i : Nat) := group true (4*scale i)++group false (12*scale n)
def batch (n i r : Nat) := edge n i++(center n r++endRun n i)
def input (n i j : Nat) := batch n i (scale j)
def matched (n i : Nat) := input n i i
def blank (n i : Nat) := batch n i (4*scale n)

variable (n : Nat) {i j r : Nat}

theorem le (h : i≤n) : scale i≤scale n := Nat.pow_le_pow_right (by decide) (by omega)
theorem jump (h : i<j) : 8*scale i≤scale j := by
  have a := le j (show i+1≤j from h)
  rwa [scale,show 3*(i+1)=3+3*i by omega,Nat.pow_add] at a

theorem pos : 0<scale n := Nat.two_pow_pos _
theorem recover : readSize (size n)=n := by
  rw [readSize,size,show 248*scale n/248=scale n by omega,scale,Nat.log2_two_pow];omega

theorem margin (i : Nat) : size n+8≤index n i := by
  have := pos n;unfold size index;omega

theorem top (h : i≤n) : index n i≤index n n := by
  have := le n h;unfold index;omega

theorem room (h : i≤n) : occur n i<count n i := by
  have := pos n;have := le n h;unfold occur count;omega

theorem blocks (h : i≤n) : (flags n i).length=count n i := by
  simp only [flags,List.length_append,List.length_replicate]
  have := room n h;omega

theorem written (i : Nat) : writes (flags n i)=occur n i := by
  have a (x y : Nat) : writes (List.replicate x (false,false,true)++
      List.replicate y (false,false,false))=x := by
    induction x with
    | zero =>
      rw [List.replicate_zero,List.nil_append]
      induction y with
      | zero => rfl
      | succ y ih => rw [List.replicate_succ,writes,ih];rfl
    | succ x ih =>
      rw [List.replicate_succ,List.cons_append,writes,ih,Nat.add_comm];rfl
  exact a _ _

theorem width (h : i≤n) : (pre n i).length=base n i := by
  rw [pre,Cadence.length,blocks n h,base]

theorem edgeSize (h : i≤n) : (edge n i).length=span n i := by
  rw [edge,List.length_append,width n h,lead,groupSize,span]

theorem centerSize (l : r≤4*scale n) : (center n r).length=160*scale n := by
  simp only [center,List.length_append,groupSize];omega

theorem batchSize (h : i≤n) (l : r≤4*scale n) : (batch n i r).length=size n := by
  rw [batch,List.length_append,edgeSize n h,List.length_append,centerSize n l,endRun,
    List.length_append,groupSize,groupSize]
  have := le n h;unfold size span base count;omega

theorem lengthIn (h : i≤n) (l : j≤n) : (input n i j).length=size n :=
  batchSize n h (have := le n l;by omega)

theorem lengthBlank (h : i≤n) : (blank n i).length=size n := batchSize n h (Nat.le_refl _)

end Rule30.ForwardLoom.Grid
