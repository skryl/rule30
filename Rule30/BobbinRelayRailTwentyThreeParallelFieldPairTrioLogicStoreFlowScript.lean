import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowLiteral

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Iterate arbitrary signed transitions with independently addressable operands. Logical zero is reported at a fixed offset in every instruction.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

structure State where
  count : Nat
  bit : Bool
  deriving Repr, DecidableEq

structure Inst (α : Type) where
  op : Op
  key : α

abbrev Program (α : Type) := List (Inst α)
abbrev Assignment (α : Type) := α → Bool

def State.valid (q : State) (a : Inst α) (v : Assignment α) :=
  a.op.allowed q.count q.bit (v a.key)

def State.next (q : State) (a : Inst α) (v : Assignment α) : State :=
  ⟨a.op.update q.count q.bit (v a.key),a.op.next (q.bit,v a.key)⟩

def result (v : Assignment α) : Program α → State → State
  | [],q => q
  | a::p,q => result v p (q.next a v)

def legal (v : Assignment α) : Program α → State → Prop
  | [],_ => True
  | a::p,q => q.valid a v ∧ legal v p (q.next a v)

def load (v : Assignment α) : Program α → Tape → Tape
  | [],s => s
  | a::p,s => a.op.stock (v a.key) (load v p s)

def State.holds (q : State) (x : Tape) (n : Nat) := Running x n q.count q.bit

theorem load_append (v : Assignment α) (p r : Program α) (s : Tape) :
    load v (p++r) s=load v p (load v r s) := by
  induction p <;> simp_all [load]

theorem legal_append (v : Assignment α) (p r : Program α) (q : State)
    (h : legal v (p++r) q) : legal v p q ∧ legal v r (result v p q) := by
  induction p generalizing q with
  | nil => exact ⟨trivial,h⟩
  | cons a p ih =>
    rw [List.cons_append,legal] at h
    have t := ih _ h.2
    exact ⟨⟨h.1,t.1⟩,t.2⟩

theorem execute (v : Assignment α) (p : Program α) (q : State)
    (hn : 2≤n) (h : q.holds x n) (d : drop x n=load v p s) (l : legal v p q) :
    (result v p q).holds (steps x (3636*p.length)) (n+5308*p.length) ∧
    drop (steps x (3636*p.length)) (n+5308*p.length)=s := by
  induction p generalizing x n q with
  | nil => exact ⟨h,d⟩
  | cons a p ih =>
    rw [load] at d
    rw [legal] at l
    obtain ⟨u,t⟩ := a.op.step hn h d l.1
    rw [result,List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 3636,
      Nat.add_comm _ 5308,steps_add,←Nat.add_assoc]
    exact ih _ (by omega) u t l.2

theorem zero (v : Assignment α) (p r : Program α) (a : Inst α) (q : State)
    (hn : 2≤n) (h : q.holds x n) (d : drop x n=load v (p++a::r) s) (l : legal v p q) :
    steps x (3636*p.length+2271) (n+5308*p.length+3210)=
      decide ((result v p q).count=0) := by
  rw [load_append] at d
  obtain ⟨u,t⟩ := execute v p q hn h d l
  rw [load,Op.stock] at t
  rw [steps_add]
  exact a.op.zero (by omega) u t

theorem terminal (v : Assignment α) (p : Program α) (q : State)
    (hn : 2≤n) (h : q.holds x n) (d : drop x n=load v p (prefixTape [false] s))
    (l : legal v p q) :
    steps x (3636*p.length+15) (n+5308*p.length+10)=
      decide ((result v p q).count=0) := by
  obtain ⟨u,t⟩ := execute v p q hn h d l
  have g : Meter.State (steps x (3636*p.length)) (n+5308*p.length)
      (result v p q).count (false,(result v p q).bit) := by
    refine ⟨u.pulses,?_⟩
    have e : label (false,(result v p q).bit)=Field.register (result v p q).bit := by
      cases (result v p q).bit <;> rfl
    rw [e]
    exact u.mark
  rw [steps_add]
  exact g.zero (by omega) (Meter.opens t)

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
