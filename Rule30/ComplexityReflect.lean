import Rule30.ComplexityNetwork

/-!
Conditional physical interface. Mirror is a missing gate, not an axiom.
It has to work for two register states and a bounded range of counts.
It leaves the counter intact and hands the whole suffix back unchanged.
-/
namespace Rule30.Complexity.Switch
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Actions (Cell)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500
set_option Elab.async false
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.TwentyThree.ArrayBit.Parallel.Field
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Cmd

structure Mirror (cap : Nat) where
  ticks : Nat
  width : Nat
  pack : Tape → Tape
  works : ∀ {x s : Tape} {n i : Nat} {a : Cell}, 2≤n → i≤cap →
    (a=0 ∨ a=2) → Weight.State x n i a → drop x n=pack s →
    Weight.State (steps x ticks) (n+width) i (if i=0 then flip a else a) ∧
    drop (steps x ticks) (n+width)=s

namespace Mirror
variable {cap : Nat} (m : Mirror cap)

def elapsed : Cmd → Nat
  | physical p => 12*p.cost
  | reflect => m.ticks

def span : Cmd → Nat
  | physical p => p.width
  | reflect => m.width

def place : Cmd → Tape → Tape
  | physical p => p.load
  | reflect => m.pack

def later (w : Code) := (w.map m.elapsed).sum
def total (w : Code) := (w.map m.span).sum
def install (w : Code) (s : Tape) := w.foldr m.place s

theorem one {x s : Tape} {n : Nat} {r q : Reg} (c : Cmd)
    (l : 2≤n) (h : r.2≤cap) (p : Weight.State x n r.2 r.1)
    (e : drop x n=m.place c s) (f : step c r=some q) :
    q.2≤r.2+1 ∧
    Weight.State (steps x (m.elapsed c)) (n+m.span c) q.2 q.1 ∧
    drop (steps x (m.elapsed c)) (n+m.span c)=s := by
  obtain ⟨a,i⟩ := r
  cases c with
  | physical op =>
    rw [step] at f
    split at f
    · rename_i a'
      cases Option.some.inj f
      have g : op.add a≤1 := by cases op <;> simp [Weight.Op.add]; split <;> decide
      refine ⟨?_,op.step l p e a'⟩
      change op.value a i≤i+1
      unfold Weight.Op.value;omega
    contradiction
  | reflect =>
    rw [step] at f
    split at f
    · rename_i v
      cases Option.some.inj f
      exact ⟨Nat.le_succ _,m.works l h v p e⟩
    contradiction

theorem runs {x s : Tape} {n : Nat} {r q : Reg} (w : Code)
    (l : 2≤n) (h : r.2+w.length≤cap) (p : Weight.State x n r.2 r.1)
    (e : drop x n=m.install w s) (f : go w r=some q) :
    Weight.State (steps x (m.later w)) (n+m.total w) q.2 q.1 ∧
    drop (steps x (m.later w)) (n+m.total w)=s := by
  induction w generalizing x n r with
  | nil =>
    rw [go] at f
    cases Option.some.inj f
    simpa [later,total] using And.intro p e
  | cons c w ih =>
    rw [go] at f
    rw [List.length_cons] at h
    cases k : step c r with
    | none => rw [k] at f;contradiction
    | some a =>
      rw [k,Option.some_bind] at f
      have u : drop x n=m.place c (m.install w s) := e
      obtain ⟨b,g,d⟩ := m.one c l (by omega) p u k
      have z := ih (by omega) (by omega) g d f
      rw [←steps_add,Nat.add_assoc n] at z
      exact z

end Mirror
end Rule30.Complexity.Switch
