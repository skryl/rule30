import Rule30.TwoAffineFrame
import Rule30.DoubleTapeThreePairEdit

/-! A finite grid checks a guarded change of representation through an
ordinary two-counter instruction. The trit dispatch reads only the two
bank flags. Guard tests on the output need one extra endpoint at zero. -/
namespace Rule30.Two.Affine
set_option Elab.async false

open Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open PairTest (Dispatch)

structure Layout (Q : Type) where
  frame : State → Frame Q
  ux : Update
  uy : Update
  dispatch : Dispatch
  guard : State → Bool → Bool → Bool := fun _ _ _ => true

variable {Q : Type} {p : Q → Instr Q} {l k : Layout Q} {q : State}
  {x y : Nat → Nat} {c : Nat → Config Q}

def Layout.enabled (l : Layout Q) (q : State) (x y : Nat) : Prop :=
  q≠2 ∧ l.guard q (pos x) (pos y)=true

def Layout.next (l : Layout Q) (q : State) (x y : Nat) : State :=
  (l.dispatch (pos x)).value (pos y) q

def Target (p : Q → Instr Q) (k : Layout Q) (q : State) (x y : Nat) (c : Config Q) : Prop :=
  if q=2 then stopped p c else k.enabled q x y ∧ c=(k.frame q).atBank x y

def Test (p : Q → Instr Q) (l k : Layout Q) (q : State) (x y : Nat) : Prop :=
  l.enabled q x y →
    ¬stopped p ((l.frame q).atBank x y) ∧
    Target p k (l.next q x y) (l.ux.run x) (l.uy.run y) (step p ((l.frame q).atBank x y))

instance [DecidableEq Q] (p : Q → Instr Q) (l k : Layout Q) (q : State) (x y : Nat) :
    Decidable (Test p l k q x y) := by
  unfold Test Target Layout.enabled stopped
  infer_instance

theorem Target.extend (a : Family c) (hx : Line x) (hy : Line y)
    (e : Target p k q (x 0) (y 0) (c 0)) (f : Target p k q (x 1) (y 1) (c 1)) (n : Nat) :
    Target p k q (x n) (y n) (c n) := by
  unfold Target at *
  by_cases v : q=2
  · rw [if_pos v] at e ⊢
    unfold stopped
    rw [a.pc]
    exact e
  rw [if_neg v] at e f ⊢
  refine ⟨?_,a.same ((k.frame q).family hx hy) e.2 f.2 n⟩
  cases n with
  | zero => exact e.1
  | succ n =>
    unfold Layout.enabled
    rw [hx.tail n,hy.tail n]
    exact f.1

theorem along (a : Regular x) (b : Regular y)
    (u : Line (fun n => l.ux.run (x n))) (v : Line (fun n => l.uy.run (y n)))
    (e : Test p l k q (x 0) (y 0)) (f : Test p l k q (x 1) (y 1)) (n : Nat) :
    Test p l k q (x n) (y n) := by
  intro h
  have guard (j : Nat) : l.enabled q (x j) (y j) := by
    unfold Layout.enabled at h ⊢
    rw [a.pos_eq n,b.pos_eq n] at h
    rwa [a.pos_eq j,b.pos_eq j]
  have route (j : Nat) : l.next q (x j) (y j)=l.next q (x 0) (y 0) := by
    rw [Layout.next,a.pos_eq j,b.pos_eq j];rfl
  have one := (f (guard 1)).2
  rw [route 1] at one
  refine ⟨(e (guard 0)).1,?_⟩
  rw [route n]
  exact Target.extend ((l.frame q).step p a b) u v (e (guard 0)).2 one n

theorem full (e : ∀ x y : Fin 3, Test p l k q x.val y.val) (a b : Nat) :
    Test p l k q a b := by
  have row (i : Fin 3) : Test p l k q i.val b := by
    cases b with
    | zero => exact e i 0
    | succ n =>
      exact along (Regular.constant i.val) Regular.positive
        (Line.constant (l.ux.run i.val)) l.uy.positive (e i 1) (e i 2) n
  cases a with
  | zero => exact row 0
  | succ n =>
    exact along Regular.positive (Regular.constant b)
      l.ux.positive (Line.constant (l.uy.run b)) (row 1) (row 2) n

abbrev Plan (Q : Type) (d : Nat) := Fin (d+1) → Layout Q
variable {d : Nat} {z : Plan Q d}

def Valid (p : Q → Instr Q) (z : Plan Q d) :=
  ∀ j : Fin (d+1), ∀ q : State, ∀ x y : Fin 3,
    Test p (z j) (z (Schedule.loc d (j.val+1))) q x.val y.val

instance [DecidableEq Q] (p : Q → Instr Q) (z : Plan Q d) : Decidable (Valid p z) := by
  unfold Valid
  infer_instance

def phase (z : Plan Q d) (i : Nat) := z (Schedule.loc d i)

theorem Valid.all (h : Valid p z) (i : Nat) (q : State) (a b : Nat) :
    Test p (phase z i) (phase z (i+1)) q a b := by
  have r := full (h (Schedule.loc d i) q) a b
  rw [Schedule.loc.next] at r
  exact r

end Rule30.Two.Affine
