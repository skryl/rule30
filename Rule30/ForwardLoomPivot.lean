import Rule30.ForwardLoomCadenceSimulation

/-! Two independent indices. One controls an active prefix and
a trailing run of V. The other sets a single boundary in a block
of fixed size between them. Their comparison matters to exhaustion. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (U V token tape group groupSize join)
open Cadence (pad writes)

abbrev Bits := List (Bool × Bool)
def flags (s : Bits) := s.map (fun p => (p.1,p.2,true))
def pre (s : Bits) := pad (flags s)

def scale (n : Nat) := 2^n
def size (n : Nat) := 60*scale n
def readSize (N : Nat) := (N/60).log2
def index (n : Nat) := 120*scale n-8
def level (n i : Nat) := 8*scale n+2^i
def count (n i : Nat) := 6*scale n-3*2^i
def valid (n i : Nat) (s : Bits) := s.length=count n i
def span (n i : Nat) := 4*count n i
def boundary (n j : Nat) := 2*level n j
def core (n j : Nat) := tape (boundary n j) (18*scale n-boundary n j)
def endRun (i : Nat) := group false (6*2^i)
def tail (n i j : Nat) := core n j++endRun i
def input (n i j : Nat) (s : Bits) := pre s++tail n i j
def full (n i : Nat) (s : Bits) := input n i i s

def blocks : Word → Nat
  | false::_::_::_::w => blocks w+1
  | _ => 0
def operand (n : Nat) (w : Word) := ((6*scale n-blocks w)/3).log2

variable (n : Nat) {i j : Nat} {s : Bits}

theorem recover : readSize (size n)=n := by
  rw [readSize,size,show 60*scale n/60=scale n by omega,scale,Nat.log2_two_pow]

theorem le (h : i≤n) : 2^i≤scale n := Nat.pow_le_pow_right (by decide) h
theorem pos : 0<scale n := Nat.two_pow_pos _

theorem margin : size n+8≤index n := by
  have := pos n;unfold size index;omega

theorem written (s : Bits) : writes (flags s)=s.length := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [flags,List.map_cons,writes,List.length_cons]
    unfold flags at ih
    rw [ih,Nat.add_comm];rfl

theorem width (h : valid n i s) : (pre s).length=span n i := by
  rw [pre,Cadence.length,flags,List.length_map,h,span]

theorem coreSize (l : j≤n) : (core n j).length=36*scale n := by
  rw [core,Spark.Source.length]
  have := le n l
  unfold boundary level;omega

theorem lengthIn (h : valid n i s) (l : i≤n) (b : j≤n) :
    (input n i j s).length=size n := by
  rw [input,List.length_append,width n h,tail,List.length_append,coreSize n b,endRun,groupSize]
  have := le n l;unfold size span count;omega

theorem scan (s : Bits) (w : Word) : blocks (pre s++(true::w))=s.length := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    change blocks (false::p.1::p.2::true::(pre s++(true::w)))=_
    rw [blocks,ih,List.length_cons]

theorem delimiter (j : Nat) : ∃v,core n j=true::v := by
  have d : 0<boundary n j := Nat.mul_pos (by decide) (Nat.add_pos_right _ (Nat.two_pow_pos _))
  rw [core,tape,show boundary n j=boundary n j-1+1 by omega,group.eq_2]
  exact ⟨_,rfl⟩

theorem parsed (h : valid n i s) (l : i≤n) (j : Nat) :
    operand n (input n i j s)=i := by
  obtain ⟨v,e⟩ := delimiter n j
  rw [operand,input,tail,e,List.cons_append,scan,h]
  have := le n l
  rw [show (6*scale n-count n i)/3=2^i by unfold count;omega,Nat.log2_two_pow]

end Rule30.ForwardLoom.Pivot
