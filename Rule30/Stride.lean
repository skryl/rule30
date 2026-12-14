import Rule30.Packet

/-!
Prefix certificates in one- and three-tick steps. Three-tick steps use
the exact six-bit exterior bound in Packet. Single ticks use the ordinary
light cone. The sequence of step lengths may depend on the input.
-/
namespace Rule30.Stride
open Packet Plan.Packed

def parse (s : String) := s.toList.map (· == '3')

def elapsed : List Bool → Nat
  | [] => 0
  | d::ds => (if d then 3 else 1) + elapsed ds

def checkSteps (goal size n a : Nat) : List Bool → Bool
  | [] => decide (size ≤ n) && agree size a goal
  | true::ds =>
    decide (6 ≤ n) && checkSteps goal size (n-loss ((a >>> (n-6)) &&& 63))
      (evolve (a &&& ones n) 3) ds
  | false::ds =>
    decide (2 ≤ n) && checkSteps goal size (n-2) (evolve a 1) ds

theorem sound {r : Row} {i : Int} {n a target k : Nat} {ds : List Bool}
    (h : Has r i n a) (ok : checkSteps target k n a ds = true) :
    Has (run r (elapsed ds)) (i+↑(elapsed ds)) k target := by
  induction ds generalizing r i n a with
  | nil =>
    rw [checkSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
    simpa [elapsed,run] using h.replace ok.1 ok.2
  | cons d ds ih =>
    cases d with
    | false =>
      rw [checkSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
      have eq := ih (h.after (m:=n-2) 1 (by omega)) ok.2
      rw [elapsed,if_neg (by decide : ¬false=true),run_add,Int.natCast_add,← Int.add_assoc]
      exact eq
    | true =>
      rw [checkSteps,Bool.and_eq_true,decide_eq_true_eq] at ok
      have eq := ih (h.three (m:=n-loss ((a >>> (n-6)) &&& 63)) ok.1
        (by have c : loss ((a >>> (n-6)) &&& 63) ≤ 6 := by
              have z : ∀ u : Fin 64, loss u.val ≤ 6 := by decide +kernel
              exact z ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩
            omega)) ok.2
      rw [elapsed,if_pos rfl,run_add,Int.natCast_add,← Int.add_assoc]
      exact eq

end Rule30.Stride
