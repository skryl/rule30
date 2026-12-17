import Rule30.PentaTollSwiftWakeUnit

/-!
Each adjacent pair of digits has a one-tick gate. Compare two phases
one source half-period apart. If every OR at the receiving digit
agreed in those phases, the receiving digit would return after two
half-periods. It actually flips. A differing OR therefore supplies a
one-tick controlled XOR. Every finite choice of higher register bits
occurs at that gate, repeatedly on the unedited orbit.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Ruler Transit.Front
open Rotor.Front.Pair.Compass.Pulse (update)
set_option Elab.async false

def span (i : Nat) := 1*2^i
def control (x : Row) (j : Int) (t : Nat) :=
  frame x t (j+1) || frame x t (j+2)

def Gate (x : Row) (r : Nat → Int) (i t : Nat) :=
  control x (r (i+1)) t ≠ control x (r (i+1)) (t+span i)

def polarity (x : Row) (r : Nat → Int) (i t : Nat) :=
  control x (r (i+1)) t ^^ frame x t (r i)

theorem twice (i : Nat) : span (i+1)=span i+span i := by
  rw [span,span,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]

theorem tick (x : Row) (j : Int) (t : Nat) :
    frame x (t+1) j=(frame x t j ^^ control x j t) := update _ _ _

variable {x : Row} {r : Nat → Int} {i t : Nat}

theorem gate (h : Rays x 1 r) (i t : Nat) :
    ∃ u, t≤u ∧ u<t+span i ∧ Gate x r i u := by
  apply Classical.byContradiction
  intro no
  let j := r (i+1)
  have eq (u : Nat) (l : t≤u) (m : u<t+span i) :
      control x j u=control x j (u+span i) :=
    Classical.byContradiction (fun bad => no ⟨u,l,m,bad⟩)
  have invariant (n : Nat) (l : n≤span i) :
      (frame x (t+n) j ^^ frame x (t+n+span i) j) =
        (frame x t j ^^ frame x (t+span i) j) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [←Nat.add_assoc,show t+n+1+span i=t+n+span i+1 by omega,tick,tick,
        ←eq (t+n) (by omega) (by omega)]
      exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide)
        _ _ _ |>.trans (ih (by omega))
  have s := invariant (span i) (Nat.le_refl _)
  rw [Nat.add_assoc,←twice] at s
  have f : frame x (t+span (i+1)) j=(!frame x t j) := h.flip _ _
  rw [f] at s
  exact (show ∀ a b : Bool, (b ^^ !a)≠(a ^^ b) by decide) _ _ s

theorem Gate.next (g : Gate x r i t) (h : Rays x 1 r) :
    Gate x r i (t+span i) := by
  have e (j : Int) (l : r (i+1)<j) : frame x (t+span (i+1)) j=frame x t j :=
    (h.shift (i+1) _).2 _ l
  rw [Gate,Nat.add_assoc,←twice,control,control,e _ (by omega),e _ (by omega)]
  exact Ne.symm g

theorem Gate.always (g : Gate x r i t) (h : Rays x 1 r) (m : Nat) :
    Gate x r i (t+span i*m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.next h

theorem Gate.level (g : Gate x r i t) (h : Rays x 1 r) (m : Nat) :
    control x (r (i+1)) (t+span i*m) =
      (polarity x r i t ^^ frame x (t+span i*m) (r i)) := by
  induction m with
  | zero => simp [polarity]
  | succ m ih =>
    have a := g.always h m
    have e : control x (r (i+1)) (t+span i*m+span i) =
        (!control x (r (i+1)) (t+span i*m)) :=
      (show ∀ b c : Bool, b≠c → c=(!b) by decide) _ _ a
    have f : frame x (t+span i*m+span i) (r i)=(!frame x (t+span i*m) (r i)) :=
      h.flip _ _
    rw [Nat.mul_succ,←Nat.add_assoc,e,ih,f]
    exact (show ∀ b c : Bool, (!(b ^^ c))=(b ^^ !c) by decide) _ _

theorem Gate.write (g : Gate x r i t) (h : Rays x 1 r) (m : Nat) :
    let u := t+span i*m
    frame x (u+1) (r (i+1)) =
      (frame x u (r (i+1)) ^^ (polarity x r i t ^^ frame x u (r i))) := by
  dsimp only
  rw [tick,g.level h]

theorem Gate.full (g : Gate x r i t) (h : Rays x 1 r)
    (n lower : Nat) (w : Arithmetic.Tape) :
    ∃ m, lower≤m ∧
      let u := t+span i*m
      (∀ k, k<n+2 → frame x u (r (i+k))=w k) ∧
      control x (r (i+1)) u=(polarity x r i t ^^ w 0) ∧
      frame x (u+1) (r (i+1))=(w 1 ^^ (polarity x r i t ^^ w 0)) := by
  let m := find x 1 r i t w (n+2)+2^(n+2)*lower
  have u (k : Nat) (l : k<n+2) : frame x (t+span i*m) (r (i+k))=w k :=
    h.appears i t (n+2) lower w k l
  have e : lower≤2^(n+2)*lower := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have a : frame x (t+span i*m) (r i)=w 0 := u 0 (by omega)
  refine ⟨m,by unfold m;omega,u,?_,?_⟩
  · rw [g.level h,a]
  · rw [g.write h m,a,u 1 (by omega)]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
