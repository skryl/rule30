import Rule30.ClockSelectorSwitch
import Rule30.Quad.GliderRewind

/-!
Install an arbitrary further program below a fixed clock. The inverse
sees only a checkerboard, the desired lower half and the common
preparation time. Its input is independent of the branch outcome.
-/
namespace Rule30.ClockSelector
open Ruler (frame)
open Quad.Glider.Courier (Below paste rewind rewind_low rewind_high)

def checker (j : Int) (p : Nat) : Row := fun i => odd (p+((i-j)%2).toNat)

theorem still (j : Int) (p t : Nat) (i : Int) :
    frame (checker j p) t i = odd (p+t+((i-j)%2).toNat) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin]; rfl
  | succ t ih =>
    rw [HiddenTile.advance, ih, ih, ih, localRule]
    unfold odd
    have union : (decide ((p+t+((i+1-j)%2).toNat)%2=1) ||
        decide ((p+t+((i+2-j)%2).toNat)%2=1)) = true := by
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
    rw [union,Bool.xor_true]
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem checker_clock (j : Int) (p t : Nat) :
    Quiet (frame (checker j p) t) j (odd (p+t)) := by
  rw [Quiet,still,still]
  simp [odd]
  omega

variable {x y : Row} {j : Int} {t p N : Nat}

theorem same_tick {b : Bool}
    (h : Below (frame x t) (frame y t) j)
    (u : Quiet (frame x t) j b) (v : Quiet (frame y t) j b) :
    Below (frame x (t+1)) (frame y (t+1)) j := by
  intro i hi
  rw [HiddenTile.advance, HiddenTile.advance,localRule,localRule,h i hi]
  by_cases q : i+1=j
  · rw [show i+2=j+1 by omega,q,u.2,v.2]
  rw [h (i+1) (by omega)]
  by_cases r : i+2=j
  · rw [r,u.1,v.1]
  rw [h (i+2) (by omega)]

def prepare (x y : Row) (j : Int) (p N : Nat) :=
  paste x (rewind (checker j p) y j N) j

theorem above (x y : Row) (j : Int) (p N : Nat) :
    ∀ i ≥ j, prepare x y j p N i = x i := by
  intro i hi
  rw [prepare,paste,if_neg (by omega)]

theorem common (x x' y : Row) (j : Int) (p N : Nat) :
    Below (prepare x y j p N) (prepare x' y j p N) j := by
  intro i hi
  rw [prepare,paste,if_pos hi,prepare,paste,if_pos hi]

theorem ready (h : ∀ t < N, Quiet (frame x t) j (odd (p+t))) (y : Row) :
    Below (frame (prepare x y j p N) N) y j := by
  let z := rewind (checker j p) y j N
  have g (t : Nat) (ht : t ≤ N) :
      Below (frame (prepare x y j p N) t) (frame z t) j := by
    induction t with
    | zero =>
      rw [Ruler.origin,Ruler.origin]
      intro i hi
      rw [prepare,paste,if_pos hi]
    | succ t ih =>
      apply same_tick (b:=odd (p+t)) (ih (by omega))
      · rw [Quiet,Ruler.same (above x y j p N) t j (by omega),
            Ruler.same (above x y j p N) t (j+1) (by omega)]
        exact h t (by omega)
      · unfold z
        rw [Quiet,Ruler.same (rewind_high (checker j p) y j N) t j (by omega),
            Ruler.same (rewind_high (checker j p) y j N) t (j+1) (by omega)]
        exact checker_clock j p t
  intro i hi
  exact (g N (Nat.le_refl _) i hi).trans (rewind_low _ _ _ _ _ hi)

end Rule30.ClockSelector
