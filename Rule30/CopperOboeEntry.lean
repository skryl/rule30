import Rule30.CopperMinuetResult

/-! Relabel an arbitrary finite two-counter program without changing any future step or stop. -/
namespace Rule30.Copper.Oboe
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

abbrev Code (n : Nat) := Fin n → Two.Instr (Fin n)
abbrev State (n : Nat) := Two.Config (Fin n)

structure Entry where
  size : Nat
  code : Code size
  pc : Fin size

def Entry.start (p : Entry) (x y : Nat) : State p.size := ⟨p.pc,x,y⟩

variable {n m : Nat}

def liftCode (f : Fin n → Fin m) : Two.Instr (Fin n) → Two.Instr (Fin m)
  | .incX q => .incX (f q)
  | .incY q => .incY (f q)
  | .decX q r => .decX (f q) (f r)
  | .decY q r => .decY (f q) (f r)
  | .halt => .halt

def lift (f : Fin n → Fin m) (s : State n) : State m := ⟨f s.pc,s.x,s.y⟩

def runs (p : Code n) (s : State n) := Halts (Two.step p) (Two.stopped p) s

variable {p : Code n} {q : Code m} {f : Fin n → Fin m}

def carries (p : Code n) (q : Code m) (f : Fin n → Fin m) :=
  ∀i,q (f i)=liftCode f (p i)

theorem follows (h : carries p q f) (s : State n) :
    Two.step q (lift f s)=lift f (Two.step p s) := by
  rw [Two.step,Two.step]
  simp only [lift,h _]
  cases p s.pc <;> simp only [liftCode] <;> first | rfl | split <;> rfl

theorem trajectory (h : carries p q f) (s : State n) (j : Nat) :
    iterateSource (Two.step q) (lift f s) j=lift f (iterateSource (Two.step p) s j) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [iterateSource,iterateSource,follows h,ih]

theorem transfer (h : carries p q f) (s : State n) : runs q (lift f s) ↔ runs p s := by
  unfold runs Halts
  apply exists_congr
  intro j
  rw [trajectory h]
  simp only [Two.stopped,lift,h _]
  cases p (iterateSource (Two.step p) s j).pc <;> simp [liftCode]

theorem restart (s : State n) (e : ¬Two.stopped p s) :
    runs p s ↔ runs p (Two.step p s) := by
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | zero => exact False.elim (e h)
    | succ j => exact ⟨j,h⟩
  rintro ⟨j,h⟩
  exact ⟨j+1,h⟩

end Rule30.Copper.Oboe
