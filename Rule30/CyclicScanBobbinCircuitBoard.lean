import Rule30.CyclicScanBobbinCircuitGate

/-! Each input position of the original binary cyclic tag system is a constant or a copy of one variable. The board shape and total length are independent of the assignment, even for an absent residue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

inductive Input (ι : Type) where
  | bit (x : Bool)
  | site (j : ι)

structure Pin (ι : Type) where
  digit : Digit
  wire : Input ι

abbrev Board (ι : Type) := List (Pin ι)

variable {ι : Type} {k : Nat}

def Input.read (σ : ι → Bool) : Input ι → Bool
  | .bit b => b
  | .site j => σ j

/-- The five physical input bits of an entire source record. Only one
position is data-dependent, and that position depends only on the layout. -/
def draw (r : Digit) (b : Bool) : Word :=
  List.ofFn fun i : Digit => if i=r then b else false

theorem drawing (r : Digit) (b : Bool) :
    scan 0 (draw r b)=⟨0,if b then [r] else []⟩ := by decide +revert +kernel

def tape (σ : ι → Bool) (x : Board ι) : Word :=
  x.flatMap fun a => draw a.digit (a.wire.read σ)

def values (σ : ι → Bool) (x : Board ι) : Tape :=
  x.flatMap fun a => if a.wire.read σ then [a.digit] else []

theorem size (σ : ι → Bool) (x : Board ι) : (tape σ x).length=5*x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [tape,List.flatMap_cons,←tape,List.length_append,ih,draw,List.length_ofFn,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem scanned (σ : ι → Bool) (x : Board ι) :
    scan 0 (tape σ x)=⟨0,values σ x⟩ := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [tape,List.flatMap_cons,←tape,scan.append,drawing,values,List.flatMap_cons]
    rw [show (State.mk 0 (if a.wire.read σ then [a.digit] else [])).write=0 from rfl,ih]
    rfl

theorem actual {σ : ι → Bool} {x : Board ι} {u : Tape} (h : Runs k (values σ x) u) :
    read (tape σ x) (stamp (tape σ x) k)=⟨0,u⟩ := by
  rw [exact,scanned,h.done]

def onWire (b : Input ι) (u : Tape) : Board ι := u.map fun r => ⟨r,b⟩

theorem onWire.read (σ : ι → Bool) (b : Input ι) (u : Tape) :
    values σ (onWire b u)=if b.read σ then u else [] := by
  induction u with
  | nil => simp [values,onWire]
  | cons r u ih =>
    rw [onWire,List.map_cons,←onWire,values,List.flatMap_cons,←values,ih]
    cases h : b.read σ <;> simp [h]

def fixed (n : Nat) (u : Tape) : Board ι := onWire (.bit true) (lift n u)
def signal (n : Nat) (b : Input ι) := onWire b (lift n [3])

theorem fixed.produces (σ : ι → Bool) (n : Nat) (u : Tape) :
    Runs n (values σ (fixed n u)) u := by
  rw [fixed,onWire.read,Input.read,if_pos rfl]
  exact delayed n u

theorem signal.produces (σ : ι → Bool) (n : Nat) (b : Input ι) :
    Runs n (values σ (signal n b)) (pulse (b.read σ)) := by
  rw [signal,onWire.read,pulse]
  split
  · exact delayed _ _
  exact Runs.neutral _

theorem values.append (σ : ι → Bool) (x y : Board ι) :
    values σ (x++y)=values σ x++values σ y := List.flatMap_append

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
