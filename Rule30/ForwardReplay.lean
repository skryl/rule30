import Rule30.ForwardProgram

/-!
A shorter representative for each individual newly allocated window.
The first n successive packet transfers expose the same local word
as the sparse visit n. Only the sparse visits restore all old words
at once.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

variable (D : Nat) (v : Nat → Pair) (f : Nat → Update)

theorem short_opcode (n : Nat) : opcode D f (D+n)=plan (f D) n := by
  by_cases h : n=0
  · subst n;rw [opcode,if_pos (by omega)];rfl
  rw [opcode,if_neg (by omega)]
  exact (if_neg h).symm

theorem short_value (n : Nat) :
    valueAt D v f (D+n)=eval (plan (f D)) (v D) n := by
  induction n with
  | zero => rw [Nat.add_zero,(installed D v f (Nat.le_refl _)).1];rfl
  | succ n ih =>
    rw [← Nat.add_assoc,produced,short_opcode,ih,eval]

def short (n : Nat) := passes (seed D v f) (6*n)

theorem short_pair (n : Nat) :
    Window (short D v f n) (110*D+address n)
      (valueAt D v f (D+n)) (opcode D f (D+n)) := by
  have a := launches D v f n
  rw [shifted] at a
  rw [short_value,short_opcode]
  exact window_of_entry a

theorem identical (n j : Nat) (a : j<110) :
    frame D (seed D v f) n 0 (base D n+j)=
    short D v f n (110*D+address n+j) := by
  have h : base D n+j<span D (n+1) := by
    have w : base D n+110≤span D (n+1) := wider D (Nat.le_succ n)
    omega
  rw [timed _ _ _ _ _ h,base,count,Nat.add_zero,short]
  cases n with
  | zero => rfl
  | succ n =>
    have q := gap D n
    obtain ⟨l,b⟩ := Nat.exists_eq_succ_of_ne_zero (show slot D (n+1)≠0 by omega)
    have r : eval (plan (f D)) (v D) (l+1)=eval (plan (f D)) (v D) (n+1) := by
      rw [show l+1=slot D (n+1) from b.symm,← generated,short_value]
    rw [b]
    by_cases u : j<40
    · have head (k : Nat) :
          short D v f (k+1) (110*D+address (k+1)+j)=
          label (eval (plan (f D)) (v D) (k+1)) j := by
        have e := launches D v f k
        rw [shifted] at e
        rw [short,Nat.mul_succ,passes_add,step_at,← Nat.add_assoc,
          e.finish.1 _ u,action,eval]
      exact (head l).trans ((congrArg (fun s => label s j) r).trans (head n).symm)
    have payload (k : Nat) :
        short D v f (k+1) (110*D+address (k+1)+j)=stream stockProgram (j-40) := by
      have e := congrFun (launches D v f (k+1)).rest (j-40)
      have w : shift (plan (f D)) (k+1)=stockProgram := by
        funext i
        rw [shift,plan,if_neg (by omega)]
        rfl
      rw [Loop.drop,w,show 110*D+address (k+1)+40+(j-40)=110*D+address (k+1)+j by omega] at e
      exact e
    exact (payload l).trans (payload n).symm

end Rule30.Twin.Dual.Bank
