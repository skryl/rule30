import Rule30.TwoColumnTransfer

/-! With one usable increment per axis a sufficiently high simultaneous
peak forces every usable INC X to be followed by DEC Y, and conversely. -/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}

variable {i' j' : Label m}

theorem uniqueY (u : single (swapped p)) (a : p q=.incY i') (e : p i'≠.halt)
    (c : p r=.incY j') (d : p j'≠.halt) : q=r := by
  refine u _ i' _ j' (by simp [swapped,a]) ?_ (by simp [swapped,c]) ?_
  · cases k : p i' <;> simp [swapped,k] <;> contradiction
  cases k : p j' <;> simp [swapped,k] <;> contradiction

theorem Rise.after (a : Rise p s) (u : single p) (d : p s.pc=.incX q) :
    (∀ r z, p q≠.decX r z) ∧ ∀ r, p q≠.incX r := by
  have l : s.x<(step p (step p s)).x := a.higher 2 (by omega) (by omega)
  have k : p (step p s).pc≠.halt := a.running 1 (by omega)
  simp only [step,d] at k
  have g : p (step p (step p s)).pc≠.halt := a.running 2 (by omega)
  constructor
  · intro i j t
    simp [step,d,t] at l
  intro i t
  simp only [step,d,t] at g
  have v := u _ _ _ _ d k t g
  obtain ⟨h,b,x⟩ := a.first
  have f := Height.falls b (i:=0) (j:=1) (by omega) (by omega)
    (by change s.pc=(step p s).pc;simp only [step,d];exact v) (by change s.y=(step p s).y;simp [step,d])
    (by intro r e l;rw [show r=0 by omega];exact a.high)
  have := a.higher 1 (by omega) (by omega)
  change (stateAt p s 1).x<s.x at f
  omega

theorem price (u : pair p) (a : Rise p s) {v : State m} (c : Rise (swapped p) v)
    (d : p s.pc=.incX q) : ∃ n z, p q=.decY n z := by
  obtain ⟨j,y,y'⟩ := c.inc
  have e : p v.pc=.incY j := by
    cases l : p v.pc <;> simp [swapped,l] at y <;> simp [y]
  have k : p j≠.halt := by intro h;exact y' (by simp [swapped,h])
  have l : p (step p s).pc≠.halt := a.running 1 (by omega)
  simp only [step,d] at l
  cases t : p q with
  | incX i => exact False.elim ((a.after u.1 d).2 _ t)
  | decX i j => exact False.elim ((a.after u.1 d).1 _ _ t)
  | halt => contradiction
  | decY n z => exact ⟨n,z,rfl⟩
  | incY r =>
    have z : p (step p (step p s)).pc≠.halt := a.running 2 (by omega)
    simp only [step,d,t] at z
    have g := uniqueY u.2 e k t z
    rw [g] at e
    rw [show j=r by rw [t] at e;exact (Instr.incY.inj e).symm] at y
    cases f : p r with
    | halt => contradiction
    | incY i => exact False.elim ((c.after u.2 y).2 i (by simp [swapped,f]))
    | decY i j => exact False.elim ((c.after u.2 y).1 i j (by simp [swapped,f]))
    | decX i j =>
      have l : s.x<(step p (step p (step p s))).x := a.higher 3 (by omega) (by omega)
      simp [step,d,t,f] at l
    | incX i =>
      have z0 : p (step p (step p (step p s))).pc≠.halt := a.running 3 (by omega)
      simp only [step,d,t,f] at z0
      have w := u.1 _ _ _ _ d l f z0
      obtain ⟨h,b,x⟩ := a.first
      refine False.elim (Height.skip b (n:=2) (dx:=1) (dy:=1) (by omega) (by omega) ?_ ?_)
      · change step p (step p s)=_
        simp only [step,d,t,Height.lift];rw [w]
      intro m r
      rcases (show m=0 ∨ m=1 by omega) with r|r <;> subst m <;>
        simp [stateAt,iterateSource,Height.lift,Paths.chosen,step,d,t]

end Rule30.Two.Column.Path.Transfer
