import Rule30.CopperColumn
import Rule30.CompassSirenGate

/-! Every legal appendant has one of two exact stopping ranks
at the first clearance of the old end plus four. The same
statement includes the empty appendant. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue (Panel body limit launch)
open Siren (flag encode)
open Plan (Target)

def ear (j : Nat) (u : Word) := limit j u+4

def delay (j : Nat) (u v : Word) :=
  2^(ear j u)*(body v/16+1)-launch j (u++v)

def row (q : Panel) (j : Nat) (u v : Word) :=
  q.after (q.deck j (u++v)) (delay j u v)

def Legal (v : Word) := v=flag ∨ ∃ w, v=encode w

def level (j : Nat) (u v : Word) := ear j u+(if v=flag then 2 else 0)

variable (q : Panel) (j : Nat) (u v : Word)

theorem first : q.First (q.deck j (u++v)) (q.clear (ear j u)) (delay j u v) :=
  (Siren.raw q j u v).1

theorem aligned :
    row q j u v=q.stream (2^(ear j u)*(body v/16+1)) := by
  have p := (first q j u v).1
  rw [delay] at p
  rw [row,delay,Queue.Panel.deck,q.clock,Nat.add_sub_of_le (by omega)]

theorem legal (p : Target) (n : Nat) (b : Bool) :
    Legal (Queue.production (Siren.target p).prog n b) :=
  Siren.outputs p (Queue.phase (Siren.target p).prog n) b

theorem rank (h : Legal v) : q.touch (row q j u v) (level j u v) := by
  rw [aligned,level]
  split
  · rename_i e;subst v
    rw [show body flag/16+1=2^2*(2*19+1) by decide,←Nat.mul_assoc,←Nat.pow_add]
    exact q.tagged ..
  · rename_i e
    rcases h with f | ⟨w,rfl⟩
    · contradiction
    have d := Siren.ordinaryBit w
    rw [Nat.add_zero,show body (encode w)/16+1=2*(body (encode w)/16/2)+1 by omega]
    exact q.tagged ..

theorem columnBit (h : Legal v) :
    run (row q j u v) (lag q (ear j u)) (site q (ear j u))=decide (v=flag) := by
  have c := rank q j u v h
  rw [level] at c
  by_cases e : v=flag
  · rw [if_pos e] at c
    obtain ⟨_,a,b,_⟩ := reach q _ (ear j u) _ c (Nat.le_refl _)
    rw [passage q _ _ a,b,decide_eq_true e];rfl
  rw [if_neg e,Nat.add_zero] at c
  rw [passage q _ _ c.1,c.2,decide_eq_false e];rfl

theorem localPair (h : Legal v) :
    pair (row q j u v) q.source (q.distance (ear j u)/2) ↔ v=flag := by
  have g : ear j u+2≤level j u v ∨ ear j u=level j u v := by
    unfold level;split <;> omega
  rw [pulse _ _ _ _ (rank q j u v h) g,level]
  by_cases e : v=flag <;> simp [e]

end Rule30.Copper
