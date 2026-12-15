import Rule30.TwoSixValveNorFormula

/-!
Truth-table synthesis. The table is a compile-time object, and
both subformulas of every conditional execute on every input.
Only fixed-address equality sends occur in the launch schedule.
-/
namespace Rule30.Two.Six.Valve.Nor
open Arithmetic (Tape)

def Local (n : Nat) (f : Tape → Bool) :=
  ∀ x y, (∀ j, j<n → x j=y j) → f x=f y

def push (b : Bool) (x : Tape) : Tape
  | 0 => b
  | j+1 => x j

theorem Local.tail {n : Nat} {f : Tape → Bool} (h : Local (n+1) f) (b : Bool) :
    Local n (fun x => f (push b x)) := by
  intro x y e
  apply h
  intro j l
  cases j with
  | zero => rfl
  | succ j => exact e j (by omega)

def choose (s a b : Form) := Form.gate (.gate (.gate s s) a) (.gate s b)

def formula (r : Nat) : Nat → (Nat → Form) → (Tape → Bool) → Form
  | 0, _, f =>
    if f (fun _ => false) then .gate (.tap r) (.tap r)
    else .gate (.tap r) (.gate (.tap r) (.tap r))
  | n+1, w, f =>
    choose (w 0)
      (formula r n (fun j => w (j+1)) (fun x => f (push true x)))
      (formula r n (fun j => w (j+1)) (fun x => f (push false x)))

variable {n r i : Nat} {w : Nat → Form} {f : Tape → Bool} {x y : Tape}

theorem choice (x : Tape) (s a b : Form) :
    Form.eval x (choose s a b)=if Form.eval x s then Form.eval x a else Form.eval x b := by
  simp only [choose,Form.eval]
  exact (show ∀ s a b : Bool, nor (nor (nor s s) a) (nor s b)=if s then a else b by decide) _ _ _

theorem safe (l : r<i) (g : ∀ j, j<n → (w j).Safe i) (f : Tape → Bool) :
    (formula r n w f).Safe i := by
  induction n generalizing w f with
  | zero =>
    rw [formula]
    split
    · exact ⟨l,l⟩
    exact ⟨l,l,l⟩
  | succ n ih =>
    have y (j : Nat) (a : j<n) := g (j+1) (by omega)
    have e := g 0 (by omega)
    rw [formula]
    exact ⟨⟨⟨e,e⟩,ih y _⟩,e,ih y _⟩

theorem output (h : Local n f) (l : x r=false)
    (g : ∀ j, j<n → Form.eval x (w j)=y j) : Form.eval x (formula r n w f)=f y := by
  induction n generalizing w f y with
  | zero =>
    have e := h (fun _ => false) y (fun _ a => by omega)
    rw [formula,e]
    cases f y <;> simp [Form.eval,nor,l]
  | succ n ih =>
    have q : push (y 0) (fun j => y (j+1))=y := by funext j;cases j <;> rfl
    have t (b : Bool) := ih (w:=fun j => w (j+1)) (y:=fun j => y (j+1)) (h.tail b)
      (fun j p => g _ (by omega))
    rw [formula,choice,g _ (by omega),t true,t false]
    cases z : y 0 <;> rw [z] at q <;> simp [q]

theorem rooted (r n : Nat) (w : Nat → Form) (f : Tape → Bool) :
    ∃ a b, formula r n w f=.gate a b := by
  cases n with
  | zero => rw [formula];split <;> exact ⟨_,_,rfl⟩
  | succ => exact ⟨_,_,rfl⟩

end Rule30.Two.Six.Valve.Nor
