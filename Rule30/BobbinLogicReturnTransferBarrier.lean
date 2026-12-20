import Rule30.BobbinLogicReturnTransferClock
import Rule30.BobbinLogicAffine

/-! An ordinary repetition counter cannot be turned into the transfer
timer in a fixed number of sweeps. Any finite number of copies and
arbitrary fixed surrounding words are allowed. Only a first change of
the write cursor is needed to prove the obstruction. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (act rep)
open Affine (Form)
set_option Elab.async false

variable {p : Digit} {g : Form} {n m e k : Nat} {f : Nat → Nat}

theorem hidden (g : Form) (s : Tape) (n m e : Nat) (h : s.length≤e+e/2) :
    act (g.eval (n+5^e*m)) s=act (g.eval n) s := by
  induction g generalizing s with
  | fixed w => rfl
  | run w =>
    rw [Form.eval,Form.eval,Action.rep.add,Action.rep.mul,Action.append]
    exact (Affine.multiply (Affine.hidden _ _ e (by rw [Action.length];exact h)) m).1
  | pair a b ha hb =>
    rw [Form.eval,Form.eval,Action.append,Action.append,ha _ h,hb _ (by rw [Action.length];exact h)]

theorem same (p : Digit) (g : Form) (n m e i : Nat) (l : i≤e+e/2) :
    (turns (Affine.input p g (n+5^e*m)) i).write=(turns (Affine.input p g n) i).write :=
  by
    have z := congrArg State.write (Block.follows p (g.eval (n+5^e*m)) (g.eval n) i
      (fun s h => hidden g s n m e (by omega)))
    exact z

theorem synchronized {u v : State} {a b : Nat} (g : Fires (turns u k) a)
    (h : Fires (turns v k) b)
    (z : ∀i,i≤k+15*a+1 → (turns u i).write=(turns v i).write) : a=b := by
  rcases Nat.lt_trichotomy a b with l|l|l
  · have q := z (k+(15*a+1)) (by omega)
    rw [turns.add u k,turns.add v k,h.1 (15*a+1) (by omega)] at q
    exact False.elim (g.2 q)
  · exact l
  have q := z (k+(15*b+1)) (by omega)
  rw [turns.add u k,turns.add v k,g.1 (15*b+1) (by omega)] at q
  exact False.elim (h.2 q.symm)

/-- Every computed timer value persists on a whole arithmetic progression. -/
theorem repeated (h : ∀n,Fires (turns (Affine.input p g n) k) (f n))
    (n m e : Nat) (l : k+15*f n+1≤e+e/2) : f n=f (n+5^e*m) :=
  synchronized (h n) (h _) (fun i d => (same p g n m e i (Nat.le_trans d l)).symm)

theorem noInjection (h : ∀n,Fires (turns (Affine.input p g n) k) (f n)) :
    ¬(∀a b,f a=f b → a=b) := by
  intro inj
  let e := k+15*f 0+1
  have d := inj _ _ (repeated h 0 1 e (by unfold e;omega))
  have q : 0<5^e := Nat.pow_pos (by decide)
  omega

theorem constant (h : ∀n,Fires (turns (Affine.input p g n) k) (f n))
    (inc : ∀x y,x≤y → f x≤f y) (n : Nat) : f n=f 0 := by
  let e := k+15*f 0+1
  have a := repeated h 0 n e (by unfold e;omega)
  have b := inc n (0+5^e*n)
    (by rw [Nat.zero_add];exact Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide)))
  have c := inc 0 n (Nat.zero_le _)
  omega

theorem noReload (p : Digit) (g : Form) (k : Nat) :
    ¬(∀n,∃d x m s,ready d n ∧ turns (Affine.input p g n) k=state d x m s) := by
  intro h
  have j : ∀n,Fires (turns (Affine.input p g n) k) (id n) := by
    intro n
    obtain ⟨d,x,m,s,r,z⟩ := h n
    rw [z]
    exact fires r x m s
  exact noInjection j (fun _ _ e => e)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
