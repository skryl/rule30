import Rule30.TransitPinPrograms
import Rule30.Locality

/-!
A common observation tick fixes the Pascal differences of every program
on a strip moving right one site per tick. This constrains even a single
observation on arbitrary backgrounds. The exterior, padding and position
may vary between programs.
-/
namespace Rule30.Controlled.Exact.Lift.Pins
open Arithmetic

variable {m : Nat} {b : Tape}

def plant (m : Nat) (b : Tape) (z : Row) (o : Int) (x : Tape) : Row :=
  fun j => if j≤o ∧ (o-j).toNat<m ∧ b (o-j).toNat=true then x (o-j).toNat else z j

def Circuit (m : Nat) (b : Tape) :=
  ∃ t : Nat, ∀ a, Commands m b a →
    ∃ (z : Row) (o : Int), ∀ x j, j<m → b j=true →
      run (plant m b z o x) t (o+↑t-↑j) = (x j ^^ a j x)

theorem traced (m : Nat) (b : Tape) (z : Row) (o : Int) (x : Tape) (t : Nat) :
    trace (plant m b z o x) o t = trace z o t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace,trace,ih]
    have same (j : Int) (lt : j<0) :
        Cascade.frame (plant m b z o x) o t j = Cascade.frame z o t j := by
      apply light_cone
      intro i hi _
      exact if_neg (by omega)
    rw [edge,edge,same _ (by decide),same _ (by decide)]

theorem strip_loaded (z : Row) (o : Int) (x : Tape) (h : Padding b (strip z o 0) x) :
    Agree m (strip (plant m b z o x) o 0) x := by
  intro i lt
  simp only [strip,Cascade.frame,run,plant,
    show (o-(o+↑(0:Nat)-↑i)).toNat=i by omega,show o+↑(0:Nat)-↑i≤o by omega,lt,true_and]
  cases g : b i with
  | false => exact (h i g).symm
  | true => rfl

theorem Circuit.weak (c : Circuit m b) : Weak m b := by
  obtain ⟨t,l⟩ := c
  refine ⟨t,fun a d => ?_⟩
  obtain ⟨z,o,h⟩ := l a d
  have size : (trace z o t).length=t := by
    clear h l
    induction t with
    | zero => rfl
    | succ t ih => simp [trace,ih]
  refine ⟨trace z o t,strip z o 0,size,fun x p j lt q => ?_⟩
  have eq := (packet (trace z o t)).preserve (strip_loaded (m:=m) z o x p) j lt
  rw [← eq,← traced m b z o x,physical]
  exact h x j lt q

theorem Circuit.necessary (c : Circuit m b) : Fits m b := c.weak.necessary

theorem Circuit.width (c : Circuit m b) : 2*(report b m).count ≤ m+2 := c.weak.width

theorem Circuit.four (c : Circuit m b) (size : 4 ≤ (report b m).count) : 6 ≤ m := by
  have q := c.width
  omega

end Rule30.Controlled.Exact.Lift.Pins
