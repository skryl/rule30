import Rule30.ComplexityPositive
import Rule30.BobbinLogicTailPrimeWeightBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Evaluate weighted Boolean formulas on the live prime register. A formula runs
forward, contributes its weight at label 2, and runs backward. This restores
the register without erasing the accumulated pulse count.
-/

namespace Field.Pair.Prime.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Rule30.Two.Barrington (Cycle rank)

variable {α : Type} {x y s : Tape} {n i k t r l m w j : Nat}

open Positive (Pin Plan)

inductive Letter (α : Type) where
  | query : Pin α → Letter α
  | fixed : Weight.Op → Letter α

abbrev Code (α : Type) := List (Letter α)
abbrev Term (α : Type) := Formula α × Nat
abbrev Program (α : Type) := List (Term α)

def resolve (a : α → Bool) : Letter α → Weight.Op
  | .query p => .pin (Positive.load a p)
  | .fixed u => u

def script (a : α → Bool) (w : Code α) := w.map (resolve a)
def sequence (p : Plan α) : Code α := p.map Letter.query
def credit (k : Nat) : Code α := List.replicate k (.fixed (.inc 2))
def restore (f : Formula α) := Positive.compile f Cycle.a.rev true
def compile (t : Term α) : Code α :=
  sequence (Positive.plan t.1) ++ credit t.2 ++ sequence (restore t.1)

def code (u : Program α) := u.flatMap compile
def score (a : α → Bool) (t : Term α) := if t.1.eval a then t.2 else 0
def total (a : α → Bool) (u : Program α) := (u.map (score a)).sum
def capacity (u : Program α) := (u.map Prod.snd).sum

structure Carries (v : List Weight.Op) (p : Fin 5) (i : Nat) (q : Fin 5) (j : Nat) : Prop where
  safe : Weight.Safe v p i
  next : Weight.mode v p=q
  count : Weight.amount v p i=j

theorem Carries.thenDo {u v : List Weight.Op} {p q r : Fin 5}
    (h : Carries u p i q j) (g : Carries v q j r k) :
    Carries (u++v) p i r k := by
  induction u generalizing p i with
  | nil =>
    obtain ⟨-,rfl,rfl⟩ := h
    exact g
  | cons op u ih =>
    obtain ⟨⟨l,h⟩,n,c⟩ := h
    obtain ⟨e,x,y⟩ := ih ⟨h,n,c⟩
    exact ⟨⟨l,e⟩,x,y⟩

theorem plan (a : α → Bool) (v : Plan α) (p : Fin 5) (i : Nat) :
    Carries (script a (sequence v)) p i (Positive.execute a v p) i := by
  induction v generalizing p with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons g v ih =>
    obtain ⟨s,n,c⟩ := ih (Finger.update (Positive.load a g) p)
    exact ⟨⟨Nat.zero_le _,s⟩,n,c⟩

theorem add (a : α → Bool) (k : Nat) (p : Fin 5) (i : Nat) :
    Carries (script a (credit k)) p i p (i+if p=2 then k else 0) := by
  induction k generalizing i with
  | zero =>
    simp only [ite_self,Nat.add_zero]
    exact ⟨trivial,rfl,rfl⟩
  | succ k ih =>
    rw [credit,List.replicate_succ,←credit,script,List.map_cons]
    obtain ⟨s,n,c⟩ := ih ((Weight.Op.inc 2).value p i)
    refine ⟨⟨Nat.zero_le _,s⟩,n,c.trans ?_⟩
    simp only [Weight.Op.value,Weight.Op.sub,Weight.Op.add,Nat.sub_zero]
    split <;> omega

theorem restored (a : α → Bool) (f : Formula α) :
    Positive.execute a (restore f) (Positive.execute a (Positive.plan f) 2)=2 := by
  change Positive.execute a (Positive.compile f Cycle.a.rev true)
    (Positive.execute a (Positive.compile f Cycle.a true) (Balanced.relabel 3))=2
  rw [Positive.simulate,Positive.simulate]
  cases f.eval a <;> rfl

theorem one (a : α → Bool) (t : Term α) (i : Nat) :
    Carries (script a (compile t)) 2 i 2 (i+score a t) := by
  let p := Positive.execute a (Positive.plan t.1) 2
  have z : (if p=2 then t.2 else 0)=score a t := by
    unfold score
    rw [←Positive.answer t.1 a]
    simp only [p,decide_eq_true_eq]
  have h := (plan a (Positive.plan t.1) 2 i).thenDo (add a t.2 p i)
  rw [z] at h
  have g := h.thenDo (plan a (restore t.1) p _)
  rw [show Positive.execute a (restore t.1) p=2 from restored _ _] at g
  simp only [compile,script,List.map_append] at *
  exact g

theorem all (a : α → Bool) (u : Program α) (i : Nat) :
    Carries (script a (code u)) 2 i 2 (i+total a u) := by
  induction u generalizing i with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons t u ih =>
    rw [code,List.flatMap_cons,←code,script,List.map_append]
    rw [show total a (t::u)=score a t+total a u by rfl,←Nat.add_assoc]
    exact (one a t i).thenDo (ih _)

theorem bounded (a : α → Bool) (u : Program α) : total a u≤capacity u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons t u ih =>
    exact Nat.add_le_add (show score a t≤t.2 by unfold score;split <;> omega) ih

end Field.Pair.Prime.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
