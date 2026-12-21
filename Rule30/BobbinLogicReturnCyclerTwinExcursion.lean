import Rule30.BobbinLogicReturnCyclerTwinReport

/-! Preserve a fixed finite Turing computation while adding arbitrary
populations beyond the digits that could be read. The perturbations
need not be valid encodings of tapes. They witness arithmetic
constraints on every passing live layout. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
set_option Elab.async false

variable {σ : Type} (p : Table σ) (u : Program σ)

def layoutAt (c : Config σ) := u.layout c.state c.head

def extra (c : Config σ) (x y : Nat) :=
  word (layoutAt u c) (number u.radix c.west+x) (number u.radix c.east+y)

def Extended (c : Config σ) (x y : Nat) (z : State) :=
  Outcome (p c.state c.head).isSome z (extra u c x y)

/-- A path with l moves to the left and r moves to the right. -/
inductive Path : Config σ → Config σ → Nat → Nat → Prop where
  | stop (c) : Path c c 0 0
  | left {c t : Config σ} {d : Move σ} {l r : Nat}
      (e : p c.state c.head=some d) (f : d.left=true)
      (rest : Path (Turing.advance d c) t l r) : Path c t (l+1) r
  | right {c t : Config σ} {d : Move σ} {l r : Nat}
      (e : p c.state c.head=some d) (f : d.left=false)
      (rest : Path (Turing.advance d c) t l r) : Path c t l (r+1)

variable {p u} {c t : Config σ} {d : Move σ} {x y l r : Nat} {z : State}

theorem compensate (k : Nat) (w : List Bool) (x : Nat) :
    number k w+k*x=k*(number k w.tail+x)+cell (w.headD false) := by
  rw [reading k w,Nat.mul_add]
  omega

theorem insert (k : Nat) (b : Bool) (w : List Bool) (x : Nat) :
    number k (b::w)+k*k*x=k*k*(number k w.tail+x)+(k*cell (w.headD false)+cell b) := by
  rw [writing,Nat.mul_add]
  omega

theorem Extended.next (h : Extended p u c (u.radix*x) (u.radix*y) z)
    (a : passes p u) (e : p c.state c.head=some d) :
    Extended p u (Turing.advance d c) (if d.left then x else u.radix*u.radix*x)
      (if d.left then u.radix*u.radix*y else y) (turns z u.period) := by
  obtain ⟨w,i,j⟩ := h.1 (by rw [e];rfl)
  have q := a.2.2 c.state c.head
  rw [instruction,e] at q
  have b := q (c.west.headD false) (c.east.headD false)
  let k := u.radix
  have g : extra u c (k*x) (k*y) =
      word (adjust (layoutAt u c) k (cell (c.west.headD false))
        k (cell (c.east.headD false))) (number k c.west.tail+x) (number k c.east.tail+y) := by
    rw [extra,adjusted,compensate,compensate]
  rw [g] at j
  rw [i]
  have z := arrives b j
  cases g' : d.left <;>
    simpa only [Extended,extra,layoutAt,Turing.advance,Turing.step,g',Bool.false_eq_true,if_false,
      if_true,adjusted,Nat.one_mul,Nat.add_zero,insert] using z

theorem square (k n j : Nat) : k^(2*(n+1))*j=k^(2*n)*(k*k*j) := by
  rw [Nat.mul_succ,Nat.pow_add,Nat.mul_assoc,Nat.pow_two]

theorem Path.replay (g : Path p c t l r) (a : passes p u)
    (h : Extended p u c (u.radix^(l+r)*x) (u.radix^(l+r)*y) z) :
    Extended p u t (u.radix^(2*r)*x) (u.radix^(2*l)*y) (turns z (u.period*(l+r))) := by
  induction g generalizing z x y with
  | stop => simp only [Nat.add_zero,Nat.mul_zero,turns] at h ⊢;exact h
  | @left c t d l r e f _ ih =>
    rw [show l+1+r=l+r+1 by omega,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at h
    have j := h.next a e
    rw [f,if_pos rfl,if_pos rfl,Nat.mul_left_comm (u.radix*u.radix)] at j
    rw [show l+1+r=1+(l+r) by omega,Nat.mul_add u.period,Nat.mul_one,turns.add,square]
    exact ih j
  | @right c t d l r e f _ ih =>
    rw [←Nat.add_assoc,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at h
    have j := h.next a e
    simp only [f,Bool.false_eq_true,if_false] at j
    rw [Nat.mul_left_comm (u.radix*u.radix)] at j
    rw [show l+(r+1)=1+(l+r) by omega,Nat.mul_add u.period,Nat.mul_one,turns.add,square]
    exact ih j

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
