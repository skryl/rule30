import Rule30.BobbinLogicReturnUniformApply

/-!
For a specified finite number of stages, one repeated block presents
low-order radix-25 digits to an arbitrary causal Boolean program.
The response is on every third sweep. The tile depends on the number
of stages but is independent of the program, the flanks and the count.
The added controller is common to all input counts.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Branch (rank)
set_option Elab.async false

/-- Stage j can depend on precisely the first j+1 radix-25 digits. -/
def word (f : Nat → Nat → Bool) (j a : Nat) := f j (a % 25^(j+1))

variable {w : Tape} {j : Nat}

theorem rate (j : Nat) :
    5^rank (3*j+2) = 25^(j+1) ∧ 5^rank (3*j+3) = 25^(j+1) := by
  have t : 25^(j+1) = 5^(2*(j+1)) := Nat.pow_mul 5 2 _ |>.symm
  rw [t,show rank (3*j+2)=2*(j+1) by unfold rank;omega,
    show rank (3*j+3)=2*(j+1) by unfold rank;omega]
  exact ⟨rfl,rfl⟩

theorem stage (h : Front (3*j+3) w) (p : Digit) (l r : Tape) (f : Nat → Nat → Bool) :
    Consistent (3*j+2) (setup p l w r) (word f j) := by
  intro a b e
  have q := (h (3*j+2) (by omega)).compare p l r a b
  have g := (h (3*j+3) (by omega)).compare p l r a b
  rw [(rate j).1] at q
  rw [(rate j).2] at g
  have t := q.mp (agree.of_address rfl e)
  exact ⟨g.mpr t _ (Nat.le_refl _),congrArg (f j) t⟩

def Plays (h : Nat) (p : Digit) (l w r : Tape) (f : Nat → Nat → Bool) :=
  ∀ j, j<h → ∀ a, decode (probe p l w r a (3*j+3)) = word f j a

theorem suffix (h : Nat) (t : Front (3*h) w) (p : Digit) (l r : Tape)
    (f : Nat → Nat → Bool) : ∃ v, Plays h p l w (r++v) f := by
  induction h with
  | zero => exact ⟨[],fun j e => False.elim (by omega)⟩
  | succ h ih =>
    obtain ⟨v,z⟩ := ih fun j b => t j (by omega)
    obtain ⟨u,k,g⟩ := program (stage (j := h) (w := w)
      (fun j b => t j (by omega)) p l (r++v) f)
    have a (x : Nat) : setup p l w (r++(v++u)) x =
        extend (setup p l w (r++v) x) u := by simp [extend,setup,List.append_assoc]
    refine ⟨v++u,?_⟩
    intro j b x
    rw [raw,a]
    by_cases e : j=h
    · subst j; exact g x
    rw [k x _ (by omega),←raw]
    exact z j (by omega) x

/-- No supplied phase history, recalibration between stages, or bound
on the population. The stage count h must be specified in advance. -/
theorem online (h : Nat) : ∃ w, ∀ p l r f, ∃ v, Plays h p l w (r++v) f := by
  obtain ⟨w,t⟩ := uniform (3*h)
  exact ⟨w,suffix h t⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
