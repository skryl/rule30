import Rule30.CouplerStripeSelectLiteral

/-! At every stage the next command is read literally at
the head of the still-intact suffix. This includes all data bits
and the exact blank regions needed by all later commands. -/
namespace Rule30.WriteChain.Select
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)

def follow : List Record → Bool → Bool
  | [],b => b
  | r::xs,b => follow xs (emit r b)

def elapsed (z : List Bool) : List Record → List Record → Nat
  | [],_ => 0
  | _::xs,ys => ticks z (xs++ys)+elapsed z xs ys

def same (x y : Row) (w : Nat) := ∀j : Nat,j<w → x (↑j)=y (↑j)

theorem longer (z : List Bool) (xs ys : List Record) :
    size z ys≤size z (xs++ys) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons r xs ih => rw [List.cons_append,grow];omega

theorem total (z : List Bool) (xs ys : List Record) :
    size z (xs++ys)=size z ys+2*elapsed z xs ys := by
  induction xs with
  | nil => simp [elapsed]
  | cons r xs ih => rw [List.cons_append,grow,elapsed];omega

theorem route {x : Row} (z : List Bool) (xs ys : List Record) (b : Bool)
    (h : Chain x z (xs++ys) b) :
    Chain (right x (elapsed z xs ys)) z ys (follow xs b) ∧
    same (right x (elapsed z xs ys)) x (size z ys) := by
  induction xs generalizing x b with
  | nil =>
    rw [elapsed,Switch.Register.start,follow]
    exact ⟨h,fun _ _ => rfl⟩
  | cons r xs ih =>
    rw [List.cons_append] at h
    rw [elapsed,Switch.Register.add,follow]
    obtain ⟨a,c⟩ := ih _ h.step
    refine ⟨a,?_⟩
    intro j l
    rw [c _ l,h.remaining _ (Nat.lt_of_lt_of_le l (longer z xs ys))]

theorem pass (z : List Bool) (xs ys : List Record) (b : Bool) :
    let x := seed z (xs++ys) b
    let t := elapsed z xs ys
    Command (right x t) ↑(size z ys) (follow xs b) ∧
    same (right x t) x (size z ys) := by
  have h := route z xs ys b (start z _ _)
  exact ⟨h.1.command,h.2⟩

theorem point (x : Row) (i : Int) (t : Nat) (r : Record) (b : Bool)
    (a : Command (right x t) i (emit r b))
    (g : Window (right x t) i (left r b) (other r b)) (h : r.fresh=true) :
    right x t i=right x t (if b then i+2 else i+5) := by
  rw [a.1,newAddress r b h]
  cases b
  · exact g.2.2.2.1.symm
  exact g.1.symm

end Rule30.WriteChain.Select
