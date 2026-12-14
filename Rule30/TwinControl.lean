import Rule30.TwinNormal

/-!
Each diagnostic layer can be tested in isolation. In the first layer
two earlier answers independently select invert and reset. In the
second, changing the copy at offset 26 replaces a comparison result.
-/
namespace Rule30.Twin
open RingScan

def early (p : Program) (h e : Tape) : Masks := fun k =>
  ⟨h k,e k,!h k,!((p k).diff || e k)⟩

def choose (p : Program) (d : Tape) : Masks := fun k =>
  ⟨(p k).diff,(p k).diff,!(p k).diff,d k⟩

def reduce (p : Program) (h e : Tape) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 =>
    ((reduce p h e v k ^^ h k) && !(p k).diff && !e k) ^^ !(p k).neg

def selected (p : Program) (d : Tape) (v : Bool) : Nat → Bool
  | 0 => v
  | k+1 => (selected p d v k && d k) ^^ !(p k).neg

variable {n k : Nat} (p : Program) (h e d : Tape) (v : Bool)

theorem early_step (k : Nat) :
    result (p k) (early p h e k) v=
    (((v ^^ h k) && !(p k).diff && !e k) ^^ !(p k).neg) := by
  unfold result main effective early
  cases (p k).diff <;> cases v <;> cases h k <;> cases e k <;> cases (p k).neg <;> rfl

theorem chosen_step (k : Nat) :
    result (p k) (choose p d k) v=((v && d k) ^^ !(p k).neg) := by
  unfold result main effective choose
  cases (p k).diff <;> cases v <;> cases d k <;> cases (p k).neg <;> rfl

theorem early_carry (k : Nat) : carry p (early p h e) v k=reduce p h e v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [carry,ih,early_step,reduce]

theorem chosen_carry (k : Nat) : carry p (choose p d) v k=selected p d v k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [carry,ih,chosen_step,selected]

theorem no_later_edit (n : Nat) :
    edit₂ (early p h e) n (read₂ p (early p h e) n v)=read₂ p (early p h e) n v :=
  natural₂ _ (fun _ a => (physical p (early p h e) v a).equalB)
    (fun _ a => (physical p (early p h e) v a).branch)

theorem no_earlier_edit (n : Nat) :
    edit₁ (choose p d) n (read₁ p n v)=read₁ p n v :=
  natural₁ _ (fun _ a => (physical p (choose p d) v a).xorB)
    (fun _ a => (physical p (choose p d) v a).operand)

theorem early_date (n : Nat) :
    read₃ p (early p h e) n v=
    atTime (edit₁ (early p h e) n (read₁ p n v)) (date₃ n-date₁ n) := by
  have a := order n
  rw [read₃,no_later_edit,read₂,following]
  rw [show date₂ n-date₁ n+(date₃ n-date₂ n)=date₃ n-date₁ n by omega]

theorem chosen_date (n : Nat) :
    read₃ p (choose p d) n v=atTime
    (edit₂ (choose p d) n (atTime (seed p n v) (date₂ n))) (date₃ n-date₂ n) := by
  rw [read₃,read₂,no_earlier_edit,read₁,following,
    Nat.add_sub_of_le (Nat.le_of_lt (order n).2.1)]

theorem early_value (a : k<n) :
    atTime (edit₁ (early p h e) n (read₁ p n v)) (date₃ n-date₁ n) (index k+41)=
      reduce p h e v (k+1) := by
  rw [← early_date,(physical _ _ _ a).output,early_carry,early_step,reduce]

theorem choose_value (a : k<n) :
    atTime (edit₂ (choose p d) n (atTime (seed p n v) (date₂ n)))
      (date₃ n-date₂ n) (index k+41)=selected p d v (k+1) := by
  rw [← chosen_date,(physical _ _ _ a).output,chosen_carry,chosen_step,selected]

end Rule30.Twin
