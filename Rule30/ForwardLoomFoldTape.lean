import Rule30.ForwardLoomFold

/-! Two freely chosen quantities. The prefix may scatter its
active writes in any order among three allowed block types.
The separate middle field has fixed length. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (U V token tape group groupSize join pop)
open Cadence (Flags writes pad)

def size (n : Nat) := 60*n
def readSize (N : Nat) := N/60
def index (n : Nat) := 112*n-4*pop n-4
def count (n b : Nat) := 4*n-b
def active (n b : Nat) := 2*n-b
def span (n b : Nat) := 4*count n b
def boundary (n c : Nat) := 16*n+2*c
def residual (n b c : Nat) := 8*n+b-2*c
def core (n c : Nat) := tape (boundary n c) (6*n-2*c)
def endRun (b : Nat) := group false (2*b)
def tail (n b c : Nat) := core n c++endRun b
def input (n b c : Nat) (s : Flags) := pad s++tail n b c
def payload (n b c : Nat) := tape (boundary n c) (residual n b c)

def clean (s : Flags) :=
  ∀p∈s,p.1=false ∧ (p.2.2=true → p.2.1=true)

structure Valid (n b : Nat) (s : Flags) : Prop where
  pos : 0<b
  le : b≤n
  length : s.length=count n b
  written : writes s=active n b
  allowed : clean s

def good (n b c : Nat) := b≤c ∧ (∃j,c=2^j) ∧ c∣n
def legal (n b c : Nat) := good n b c ∨ 3*c<b

variable (n : Nat) {b c : Nat} {s : Flags}

theorem recover : readSize (size n)=n := by unfold readSize size;omega

theorem Valid.positive (h : Valid n b s) : 0<n := Nat.lt_of_lt_of_le h.pos h.le

theorem legal.bound (h : Valid n b s) (l : legal n b c) : c≤n := by
  rcases l with a|a
  · exact Nat.le_of_dvd (h.positive n) a.2.2
  have := h.le;omega

theorem margin (h : 0<n) : size n+8≤index n := by
  have := Spark.Source.popSmall n;unfold size index;omega

theorem width (h : Valid n b s) : (pad s).length=span n b := by
  rw [Cadence.length,h.length,span]

theorem coreSize (l : c≤n) : (core n c).length=44*n := by
  rw [core,Spark.Source.length];unfold boundary;omega

theorem lengthIn (h : Valid n b s) (l : c≤n) : (input n b c s).length=size n := by
  rw [input,List.length_append,width n h,tail,List.length_append,coreSize n l,endRun,groupSize]
  have := h.le;unfold size span count;omega

theorem produced (h : Valid n b s) (l : c≤n) :
    tail n b c++group false (writes s)=payload n b c := by
  rw [tail,core,endRun,payload,tape,tape,List.append_assoc,List.append_assoc,←join,←join,h.written]
  have a := h.le
  congr 2
  unfold residual active;omega

end Rule30.ForwardLoom.Fold
