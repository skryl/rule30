import Rule30.CouplerStripeBankOrder
import Rule30.CouplerStripeBankWrite

/-! Every earlier visit returns the entire literal register, including data outside the gate. The first pulse changes just the controlled XOR target. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def range (w : Nat) (i : Int) := 10-↑w≤i ∧ i<10

theorem returnCell (x : Row) (w q : Nat) (i : Int) (l : range w i) :
    ray (idle x) (visit w q) i=x i := by
  rw [restore x w q i l.1,idle,if_pos l.2]

theorem silent (y : Row) (w q : Nat) (i : Int) (l : range w i) :
    ray (join (Dock.quiet Dock.pair) y) (visit w q) i=y i := by
  rw [held (fun j _ => quiet y j) i l.2,returnCell _ w q i l,free _ _ _ l.2]

theorem earlier (w a b : Nat) (y : Row) (q : Nat) (e : q≤min a b)
    (i : Int) (l : range w i) :
    ray (setup w a b y) (visit w q) i=y i := by
  have u : visit w q<visit w (min a b+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le e) (positive _)
  have z := stamp w a b
  have h := fire w a b y
  rw [held (fun j hj => h.waiting j (by omega)) i l.2,returnCell _ w q i l,setup,free _ _ _ l.2]

theorem later (w a b : Nat) (y : Row) (i : Int) (l : range w i) :
    ray (setup w a b y) (visit w (min a b+1)) i=replaceAt y (decide (a≤b)) i := by
  have h := fire w a b y
  have n : 0<w := by unfold range at l;omega
  have m : range w 9 := by unfold range;omega
  rw [←stamp,h.write i l.2,stamp,replaceAt,replaceAt,returnCell _ _ _ _ l,
    returnCell _ _ _ _ m,setup,free _ _ _ l.2,free _ _ 9 (by decide)]
  rfl

theorem payload (w a b : Nat) (n : 2≤w) (y : Row) :
    let x := setup w a b y
    let t := visit w (min a b+1)
    ray x t 9=y 9 ∧ ray x t 8=(y 8 ^^ (decide (a≤b) && y 9)) ∧
      ∀i,range w i → i≠8 → ray x t i=y i := by
  refine ⟨later w a b y 9 (by unfold range;omega),later w a b y 8 (by unfold range;omega),?_⟩
  intro i l e
  rw [later _ _ _ _ i l,replaceAt,if_neg e]

end Rule30.WriteChain.Bank
