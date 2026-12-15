import Rule30.Plan.Pinned
import Rule30.Locality

/-!
A persistent stationary bit at an exact even delay. Start with the
alternating left exterior ending in a one at −2d and blank sites
through 2d. The entire remaining right side is arbitrary.
-/
namespace Rule30.Double.Depth.Timer
open Plan.Pinned

def stripe (i : Int) : Row := fun j => decide (j≤i ∧ (i-j)%2=0)

theorem stripe_two (i : Int) : run (stripe i) 2=stripe (i+2) := by
  funext j
  have e : j≤i-2 ∨ j=i-1 ∨ j=i ∨ j=i+1 ∨ j=i+2 ∨ i+2<j := by omega
  simp only [run,step,localRule,stripe]
  rcases e with h|h|h|h|h|h
  · by_cases p : (i-j)%2=0 <;> repeat' first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)]
    all_goals rfl
  all_goals repeat' first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)]
  all_goals rfl

theorem stripe_after (i : Int) (d : Nat) : run (stripe i) (2*d)=stripe (i+2*d) := by
  induction d with
  | zero => simp [run]
  | succ d ih => rw [Nat.mul_succ,run_add,ih,stripe_two,
      show i+2*↑d+2=i+2*↑(d+1:Nat) by omega]

variable {x : Row} {d : Nat} (h : ∀ j≤(↑(2*d:Nat):Int), x j=stripe (-↑(2*d:Nat)) j)
include h

theorem silent (t : Nat) (l : t<2*d) : run x t 0=false := by
  have blank (n : Nat) (i : Int) : run (fun _ => false) n i=false := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [run,step,ih,ih,ih];rfl
  rw [← blank t 0]
  apply light_cone
  intro i a b
  rw [h i (by omega),stripe,decide_eq_false (by omega)]

theorem locked : Held (run x (2*d)) 0 := by
  have e (i : Int) (a : i≤0) : run x (2*d) i=stripe 0 i := by
    have g : run x (2*d) i=run (stripe (-↑(2*d:Nat))) (2*d) i :=
      light_cone (fun j _ u => h j (by omega))
    rw [g,stripe_after,show -(↑(2*d:Nat):Int)+2*d=0 by omega]
  apply pin_of_alternating
  refine ⟨by rw [e 0 (by decide)];rfl,?_⟩
  intro j l
  rw [e _ (by omega),e j l,stripe,stripe]
  by_cases p : (0-j)%2=0
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)];rfl
  rw [decide_eq_true (by omega),decide_eq_false (by omega)];rfl

theorem signal (t : Nat) : run x t 0=decide (2*d≤t) := by
  by_cases e : 2*d≤t
  · rw [decide_eq_true e,← Nat.add_sub_of_le e,run_add]
    exact locked h _
  rw [decide_eq_false e,silent h t (by omega)]

end Rule30.Double.Depth.Timer
