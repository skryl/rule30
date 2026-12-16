import Rule30.ForwardLoomBobbinCenter

namespace Rule30.ForwardLoom.Bobbin.Fifo.Action

def error (a b : Tape) : Test := fun x=>shift a x-shift b x

theorem cross (a b w xs : Tape) (e : act a xs=act b xs) :
    error (a++w++b) (b++w++a) xs=diff (error a b) (b++w) xs := by
  have g (a b c d e : Digit) : a+b+c-(d+b+e)=a-d-(e-c) := by
    apply Fin.ext
    simp only [Fin.sub_def,Fin.add_def]
    omega
  simp only [error,diff,shift.product,append,e]
  exact g _ _ _ _ _

variable {k n : Nat} {a b : Tape}

theorem Near.enlarge (h : Near k 0 a b) (g : Vanish k n (error a b)) :
    Near (k+1) n a b := by
  induction n generalizing a b with
  | zero =>
    intro z l
    obtain ⟨xs,p,rfl,q⟩ := split l
    have e : shift a xs=shift b xs :=
      (show ∀u v : Digit,u-v=0 → u=v by decide) _ _ (g xs q)
    rw [last,last,e,h xs q]
  | succ n ih =>
    intro w
    exact ih (h.promote 1 w)
      ((g (b++w)).agree (fun x l=>(cross _ _ _ _ (h x l)).symm))

theorem Near.lift (h : Near k n a b) : Near (k+1) (5^k+n) a b := by
  induction n generalizing a b with
  | zero => exact h.enlarge (vanished _ _)
  | succ n ih => exact fun w=>ih (h w)

def classBound : Nat → Nat
  | 0 => 0
  | k+1 => 5^k+classBound k

theorem all (k : Nat) (a b : Tape) : Near k (classBound k) a b := by
  induction k with
  | zero =>
    intro x l
    rw [List.eq_nil_of_length_eq_zero l]
    rfl
  | succ k ih => exact ih.lift

end Rule30.ForwardLoom.Bobbin.Fifo.Action
