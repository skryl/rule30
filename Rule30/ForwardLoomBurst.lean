import Rule30.ForwardWeaveVisit
import Rule30.Plan.Pass

/-!
Three auxiliary wires on one physically routed westward burst. A programmed
bit sees only the immediate input and a one-tick delay. It changes neither
the timing nor the contents of any earlier data pulse.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

abbrev Wire := Nat → Bool

structure Burst where
  data : Wire
  rear : Wire
  probe : Wire

def delay (x : Wire) : Wire
  | 0 => false
  | i+1 => x i

def pulse (n : Nat) : Wire := fun i => decide (n=i)

/-- Zero is the absence of a data pulse. The third wire is a strobe,
not a count or a copy of the length. -/
def train (u : Word) (n : Nat) : Burst :=
  ⟨fun i => (u[i]?).getD false,pulse u.length,pulse n⟩

def put (b : Bool) (x : Burst) : Burst :=
  ⟨fun i => x.data i || (x.rear i && b),delay x.rear,x.probe⟩

def emit : Word → Burst → Burst
  | [],x => x
  | b::a,x => emit a (put b x)

def advance (x : Burst) : Burst := {x with probe := delay x.probe}

def Select (x : Burst) (b : Bool) := ∃ i, x.probe i=true ∧ x.data i=b

def Contact (x : Burst) := ∃ i, x.probe i=true ∧ x.rear i=true

variable {x : Burst} {u a : Word} {n i j : Nat} {b : Bool}

theorem delayed (i : Nat) : delay (pulse i)=pulse (i+1) := by
  funext k
  cases k <;> simp [delay,pulse]

theorem bit (u : Word) (n : Nat) (b : Bool) :
    put b (train u n)=train (u++[b]) n := by
  simp only [put,train,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
    delayed,Burst.mk.injEq,and_true]
  funext i
  by_cases h : i<u.length
  · simp [List.getElem?_append_left h,pulse,show u.length≠i by omega]
  rw [List.getElem?_eq_none (by omega : u.length≤i),List.getElem?_append_right (by omega)]
  by_cases g : u.length=i
  · subst i
    simp [pulse]
  simp [pulse,g,List.getElem?_eq_none (by simp;omega : [b].length≤i-u.length)]

theorem append (a u : Word) (n : Nat) :
    emit a (train u n)=train (u++a) n := by
  induction a generalizing u with
  | nil => simp [emit]
  | cons b a ih => simp [emit,bit,ih]

theorem rotate (u : Word) (n : Nat) :
    advance (train u n)=train u (n+1) := by simp [advance,train,delayed]

theorem select : Select (train u n) b ↔ (u[n]?).getD false=b := by
  simp [Select,train,pulse]

theorem contact : Contact (train u n) ↔ n=u.length := by
  simp [Contact,train,pulse,eq_comm]

theorem retained (a : Word) (h : i<u.length) :
    (emit a (train u n)).data i=(train u n).data i := by
  rw [append]
  simp [train,List.getElem?_append_left h]

/-- A committed choice is just an OR latch. There is never a clear.
A completed selection persists through all remaining ticks. -/
def latch (x : Burst) : Nat → Bool
  | 0 => false
  | i+1 => latch x i || (x.probe i && x.data i)

theorem latched (u : Word) (n i : Nat) :
    latch (train u n) i=(decide (n<i) && (u[n]?).getD false) := by
  induction i with
  | zero => simp [latch]
  | succ i ih =>
    rw [latch,ih]
    by_cases e : n=i
    · subst i
      simp [train,pulse]
    simp [train,pulse,e,show (n<i+1)=(n<i) from propext (by omega)]

theorem stable (h : Select (train u n) b) (e : n<i) : latch (train u n) i=b := by
  rw [latched,select.mp h,decide_eq_true e,Bool.true_and]

def quiet (x : Burst) (i : Nat) :=
  x.data i=false ∧ x.rear i=false ∧ x.probe i=false

theorem over (h : u.length<i) (g : n<i) : quiet (train u n) i := by
  simp [quiet,train,List.getElem?_eq_none (by omega : u.length≤i),pulse,
    Nat.ne_of_lt h,Nat.ne_of_lt g]

end Rule30.ForwardLoom
