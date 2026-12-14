import Rule30.Pulse
import Rule30.Plan.Packed

/-!
Check a finite table of right-moving register transitions. Pack one bit
from each row at a site into consecutive lanes of a natural number.
The proof tracks the entire right half-line at each tick, including the
blank tail. Sites to the left of the register are unrestricted.
-/
namespace Rule30.CheckedStrip
open Plan.Packed Pulse

abbrev Samples := Nat → Nat → Bool

def snapshot (lanes : Nat) (f : Samples) : Nat → Nat
  | 0 => 0
  | n+1 => join lanes n (snapshot lanes f n) (pack (fun a => f a n) lanes)

def evolve (lanes r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => evolve lanes (update lanes r) n

def Ready (x : Row) (w : Nat) (f : Nat → Bool) : Prop :=
  ∀ i : Nat, x i = (decide (i < w) && f i)

variable {j L w n : Nat} {f g : Samples} {x : Row}

theorem get (hj : j < L) (i : Nat) :
    bit L (snapshot L f w) i j = (decide (i < w) && f j i) := by
  induction w with
  | zero => simp [snapshot,bit]
  | succ w ih =>
    rw [snapshot]
    by_cases hi : i < w
    · rw [join_left hj hi,ih,decide_eq_true hi,decide_eq_true (by omega)]
    rw [join_right (by omega)]
    by_cases eq : i = w
    · subst i
      simp [bit,pack_bit,hj]
    have far : L ≤ L*(i-w)+j := by
      have ll := Nat.mul_le_mul_left L (show 1 ≤ i-w by omega)
      omega
    simp [bit,pack_bit,Nat.not_lt.mpr far,show ¬i<w+1 by omega]

theorem trace {r : Nat} (h : ∀ i : Nat, bit L r i j = x i) (t i : Nat) :
    bit L (evolve L r t) i j = cell x t i := by
  induction t generalizing i with
  | zero => simpa [evolve] using h i
  | succ t ih =>
    have next (a : Nat) (m : Nat) : evolve L a (m+1) = update L (evolve L a m) := by
      induction m generalizing a with
      | zero => rfl
      | succ m p => exact p _
    rw [next,update_bit,ih,ih,ih,tick]
    simp [localRule]

theorem advance (hj : j < L)
    (ok : evolve L (snapshot L f w) n = snapshot L g w)
    (h : Ready x w (f j)) : Ready (cell x n) w (g j) := by
  intro i
  have start (k : Nat) : bit L (snapshot L f w) k j = x k := (get hj k).trans (h k).symm
  rw [← trace start,ok,get hj]

end Rule30.CheckedStrip
