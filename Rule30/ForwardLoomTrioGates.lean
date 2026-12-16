import Rule30.ForwardLoomTrioClock
import Rule30.ForwardLoomSpindleCircuit

/-! The same two eight-visit instructions at every command.
Each begins with a compulsory check of the previously stored phase.
All seven remaining visits stay quiet regardless of intermediate data. -/
namespace Rule30.ForwardLoom.Trio.Gates
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine
open Spur (Bits Meter)
set_option Elab.async false
set_option maxHeartbeats 9000000

def labels : Bool → List Phase
  | false => [6,5,2,0]
  | true => [1,3,8,7]

def encode : Meter → Phase
  | none => 4
  | some (r,a) => (labels a)[r.val]!

def codes : Bool → List Nat
  | false => [5,25,25,1,8,3,23,4]
  | true => [5,1,26,6,11,6,26,13]

def gate (x : Bool) : Feed := fun j => Spindle.Circuit.op (codes x)[j]!
def control (b : Bits) : Feed := fun j => gate (b (j/8)) (j%8)
def Ready (x : Row) (b : Bits) := Aligned x (control b) 0 (encode Trio.initial)
def row (b : Bits) := place (supply (control b) 0) (encode Trio.initial)
def stride := 98296

theorem alarm (m : Meter) : encode m=4 ↔ m=none := by
  cases m with
  | none => simp [encode]
  | some z =>
    rcases z with ⟨a,b⟩
    decide +revert +kernel

theorem implemented (m : Meter) (x : Bool) :
    state (gate x) 0 (encode m) 8=encode (change m x) := by
  cases m with
  | none => decide +revert +kernel
  | some z =>
    rcases z with ⟨a,b⟩
    cases x <;> cases b <;> decide +revert +kernel

theorem quiet (x : Bool) (i : Fin 8) (l : i.val≠0) :
    cost (gate x i.val).pre<5 := by cases x <;> decide +revert +kernel

theorem block (b : Bits) (k : Nat) (m : Meter) :
    state (control b) (8*k) (encode m) 8=encode (change m (b k)) := by
  have h (n : Nat) (l : n≤8) :
      state (control b) (8*k) (encode m) n=state (gate (b k)) 0 (encode m) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),control,
        show (8*k+n)/8=k by omega,show (8*k+n)%8=n by omega,Nat.zero_add]
  exact (h 8 (by decide)).trans (implemented _ _)

theorem computed (b : Bits) (k : Nat) :
    state (control b) 0 (encode Trio.initial) (8*k)=encode (read b k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,block,read]

theorem probe (b : Bits) (k : Nat) : control b (8*k)=opcode 5 := by
  rw [control,show 8*k%8=0 by omega]
  cases b (8*k/8) <;> rfl

theorem at_visit (b : Bits) (j : Nat) :
    active (control b j) (state (control b) 0 (encode Trio.initial) j) ↔
      ∃k,j=8*k ∧ read b k=none := by
  constructor
  · intro h
    have e : j=8*(j/8) := by
      apply Classical.byContradiction
      intro f
      rw [control] at h
      exact (Nat.ne_of_lt (quiet _ ⟨j%8,by omega⟩ (by dsimp;omega))) h.1
    refine ⟨_,e,?_⟩
    rw [e,probe,computed,mark,alarm] at h
    exact h
  rintro ⟨k,rfl,v⟩
  rw [probe,computed,mark,alarm]
  exact v

theorem placed (b : Bits) : Ready (row b) b := HiddenTile.Holly.Home.Nine.initial _ _ _

end Rule30.ForwardLoom.Trio.Gates
