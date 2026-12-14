import Lean.Elab.Term
import Rule30.ForwardMuxMachine

/-!
The input at ray 52 is varied independently in all four phases.
A separate law records the scratch change during each operation.
Both the transition and the data-dependent reload are checked in
the kernel using the proved parallel simulation.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Through)

def Word.scratch (w : Word) (p : Phase) (s : Bool) :=
  s ^^ match p with
    | .p0 => !w.first.left && !w.first.right
    | .p1 => !(w.first.right ^^ w.second.left)
    | .p2 => !w.first.left && w.second.left
    | .p3 => w.first.left || w.second.left

def visible := 2^54-1
def cells := 2^49 ||| 2^50 ||| 2^51 ||| 2^53

def Phase.result (p : Phase) (k : Nat) :=
  let x := (p.raw k).testBit
  ((read x).next p).seed p.next ((read x).scratch p (x 52))
def entry (p : Phase) (l r : Bool) (k : Nat) :=
  p.raw (l.toNat+2*r.toNat+4*(k%8))

/-- Only the syntax of an intermediate numeral. The two checks
below validate the segments on both sides of that numeral. -/
elab "muxMiddle%" : term => do
  return Lean.mkRawNatLit (travel (group Phase.p1.raw) (exps 3836))

private def middle := muxMiddle%

private theorem appended (x : Nat) (s t : List Nat) :
    travel x (s++t)=travel (travel x s) t := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih => exact ih _

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem across :
    travel (group Phase.p1.raw) (exps 3836)=middle := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
theorem transition (p : Phase) : Equation p.duration visible p.raw p.result := by
  cases p
  · unfold Equation;decide +kernel
  · rw [Equation,show exps Phase.p1.duration=exps 3836++[13] by decide,appended,across]
    decide +kernel
  · unfold Equation;decide +kernel
  · unfold Equation;decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem reload (p : Phase) (l r : Bool) :
    Equation (Pair.mk l r |>.delay p) cells (entry p l r) (entry p l r) := by
  cases p <;> cases l <;> cases r <;> unfold Equation <;> decide +kernel

variable {p : Phase} {x y : Tape}

theorem same (e : Through x y 53) : read x=read y := by
  rw [read,read,e 49 (by decide),e 50 (by decide),e 51 (by decide),e 53 (by decide)]

theorem Anchor.full (h : Anchor p x) :
    Through (steps x p.duration)
      (((read x).next p).seed p.next ((read x).scratch p (x 52))).testBit 53 := by
  let w := read x
  let s := x 52
  have a := w.seed_ok p s
  have r (j : Nat) := checked (j:=j) (transition p) (by cases p <;> decide) a.1
  have l := h.canonical.time p.duration
  intro i e
  have t : visible.testBit i=true := by
    rw [visible,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : i<54)]
  have z := r i (by omega) t
  have f : p.result (w.code s)=((read (w.seed p s).testBit).next p).seed p.next
      ((read (w.seed p s).testBit).scratch p ((w.seed p s).testBit 52)) := rfl
  rw [f,a.2.2.2.1,a.2.2.2.2] at z
  exact (l _ e).trans z

theorem Anchor.step (h : Anchor p x) :
    Anchor p.next (steps x p.duration) ∧ read (steps x p.duration)=(read x).next p := by
  have a := (((read x).next p).seed_ok p.next ((read x).scratch p (x 52))).2.2
  exact ⟨fun i e => (h.full _ (by omega)).trans (a.1 i e),(same h.full).trans a.2.1⟩

theorem Anchor.scratch (h : Anchor p x) :
    steps x p.duration 52=(read x).scratch p (x 52) :=
  (h.full 52 (by decide)).trans (((read x).next p).seed_ok p.next _).2.2.2.2

theorem entry_code (w : Word) (s : Bool) (p : Phase) :
    entry p w.first.left w.first.right (w.code s / 4)=w.seed p s ∧ w.code s / 4<32 := by
  cases w with
  | mk first second =>
    cases first with
    | mk l r =>
      cases second with
      | mk z d =>
        revert l r z d s
        cases p <;> decide +kernel

theorem Anchor.reload (h : Anchor p x) :
    read (steps x ((read x).first.delay p))=read x := by
  let w := read x
  let s := x 52
  let a := w.first
  obtain ⟨q,u⟩ := entry_code w s p
  have l : total (exps (a.delay p))=a.delay p := by
    have z : ∀ i j, total (exps ((Pair.mk i j).delay p))=(Pair.mk i j).delay p := by
      cases p <;> decide +kernel
    exact z a.left a.right
  have r (i : Nat) (b : i<54) (e : cells.testBit i=true) :
      steps (w.seed p s).testBit (a.delay p) i=(w.seed p s).testBit i := by
    have f := checked (ForwardMux.reload p a.left a.right) l u b e
    change steps (entry p w.first.left w.first.right _).testBit _ _ = _ at f
    rwa [q] at f
  have v : read (steps (w.seed p s).testBit (a.delay p))=read (w.seed p s).testBit := by
    rw [read,read,r 49 (by decide) (by decide),r 50 (by decide) (by decide),
      r 51 (by decide) (by decide),r 53 (by decide) (by decide)]
  exact (same (h.canonical.time (a.delay p))).trans (v.trans (same h.canonical).symm)

end Rule30.ForwardMux
