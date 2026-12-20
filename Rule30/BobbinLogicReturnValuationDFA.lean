import Rule30.BobbinLogicReturnValuationSeparate

/-! An unconditional state lower bound for the bounded programs.
Each program is one fixed tape suffix. Any deterministic finite
automaton scanning the literal binary initial words needs more
than s states to predict source exhaustion, even when restricted
to the promised exponents at most 5s and depth 6s+2. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
open HiddenTile.Ivy.Fifo (Word line)
open Action (rep)
open Tail
set_option Elab.async false

structure Automaton (s : Nat) where
  start : Fin s
  step : Fin s → Bool → Fin s
  accept : Fin s → Prop

namespace Automaton
variable {s : Nat} (a : Automaton s)

def verdict (w : Word) := a.accept (w.foldl a.step a.start)
def atBlock (n : Nat) := ((rep Trio.unit n).flatMap Gate.slot).foldl a.step a.start

theorem tail {x y : Nat} (h : a.atBlock x=a.atBlock y) (n : Nat) :
    a.atBlock (x+n)=a.atBlock (y+n) := by
  unfold atBlock at *
  rw [rep.add,rep.add,List.flatMap_append,List.flatMap_append,
    List.foldl_append,List.foldl_append,h]

theorem stretch {x y : Nat} (h : a.atBlock x=a.atBlock y) (n : Nat) :
    a.atBlock (x*n)=a.atBlock (y*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,a.tail ih,Nat.add_comm (y*n) x,
      Nat.add_comm (y*n) y,a.tail h]

theorem suffix {x y : Nat} (h : a.atBlock x=a.atBlock y) (c : Tape) :
    a.verdict (Trio.tape c x) ↔ a.verdict (Trio.tape c y) := by
  simp only [verdict,Trio.tape,Energy.literal,Trio.board,List.flatMap_append,
    List.foldl_append]
  unfold atBlock at h
  rw [h]

/-- A collision among the first s+1 powers of five persists after
multiplication by any power of five, then after the three extra
blocks and the entire literal controller suffix. -/
theorem small (c : Tape) :
    ∃m p, 0<p ∧ m+p≤s ∧ Period (fun k => a.verdict (Trio.tape c (count k))) (m+1) p := by
  obtain ⟨i,j,b,u,e⟩ := Rule30.Cascade.duplicate s
    (fun k => (a.atBlock (5^k)).val) (fun _ => Fin.isLt _)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro k h
  have z : a.atBlock (5^i)=a.atBlock (5^j) := Fin.ext e
  apply a.suffix
  apply a.tail
  have w := a.stretch z (5^(k-i))
  rw [←Nat.pow_add,←Nat.pow_add,show i+(k-i)=k by omega,
    show j+(k-i)=k+(j-i) by omega] at w
  exact w

theorem fails (c : Tape) :
    ¬Through (fun k => a.verdict (Trio.tape c (count k))) (5*s) := by
  intro r
  obtain ⟨m,p,k,u,e⟩ := a.small c
  exact limit p k m _ (fun t z b l => r t z b (by omega)) e

end Automaton

theorem enough {t z s d : Nat} {b : Bool} (w : size t z b ≤ 5*s) (h : 6*s+2≤d) :
    size t z b+t+2≤d := by
  have u : 5*t≤5^t := by
    clear w
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ]
      have p : 0<5^t := Nat.pow_pos (by decide)
      omega
  have p : 0<5*z+pick b := by cases b <;> simp [pick] <;> omega
  have g : 5^t≤size t z b := Nat.le_mul_of_pos_right _ p
  omega

/-- Unconditional. For any specified state bound s, one finite
program defeats every s-state DFA on this family of binary tapes.
The program may depend on s. -/
theorem lower {s d : Nat} (h : 6*s+2≤d) (a : Automaton s) :
    ¬∀t z b, size t z b≤5*s →
      let w := Trio.tape (program d) (count (size t z b))
      a.verdict w ↔ ∃u,line Bobbin.source w u=[] := by
  intro good
  apply a.fails (program d)
  intro t z b l
  exact (good t z b l).trans (bounded t z b (enough l h))

/-- Conditional. A fixed solution of the recurrence would give one
suffix for all state bounds at once. -/
theorem fixed {c : Phase → Tape} (r : Recurs c) {s : Nat} (a : Automaton s) :
    ¬∀t z b, size t z b≤5*s →
      let w := Trio.tape (c .scale) (count (size t z b))
      a.verdict w ↔ ∃u,line Bobbin.source w u=[] := by
  intro good
  apply a.fails (c .scale)
  intro t z b l
  exact (good t z b l).trans (uniform r t z b)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
