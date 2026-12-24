import Rule30.CouplerStripeHaloLoad

/-! Equal endpoints and equal arbitrarily deep eastern spacetime
regions for a family of different launch counts. All comparisons
use ordinary ticks. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Launch

def padTo (m n : Nat) : Word := List.replicate (12*(n-m)) false
def lane (m n : Nat) := field m false false (padTo m n)
def wall (n : Nat) := 57+12*n
def east (x : Row) (r k : Nat) := fun t i : Nat => run x t (↑r-↑k+↑t+↑i)

theorem boundary {m n : Nat} (h : m≤n) : endpoint m (padTo m n)=wall n := by
  rw [endpoint,padTo,List.length_replicate,wall]
  omega

private theorem lastOnly (n j : Nat) :
    atBit (List.replicate n false++[true]) j=decide (j=n) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [atBit]
  | succ n ih =>
    cases j with
    | zero => simp [List.replicate_succ,atBit]
    | succ j => simp only [List.replicate_succ,List.cons_append,atBit,ih,Nat.succ.injEq]

private theorem atSuffix (n j : Nat) (w : Word) :
    atBit (copies block0 n (east0 false (guard false w))) (6*n+46+j)=
    atBit (fill w++[true]) j := by
  induction n with
  | zero => rw [show 6*0+46+j=j+46 by omega];rfl
  | succ n ih =>
    rw [copies,show 6*(n+1)+46+j=6*n+46+j+6 by omega]
    exact ih

theorem tailBit {m n : Nat} (h : m≤n) (j : Int) (l : 57+12*↑m≤j) (d : j≤↑(wall n)) :
    lane m n j=decide (j=↑(wall n)) := by
  let k := (j-(57+12*↑m)).toNat
  have p : fill (padTo m n)=List.replicate (12*(n-m)) false := by
    rw [fill,padTo,List.length_replicate,show 12*(n-m)%2=0 by omega]
    simp
  rw [lane,near _ _ _ _ _ (by rw [boundary h];exact d),seed,if_neg (by omega),
    show (j-1).toNat=6*(2*m)+46+k+10 by dsimp [k];omega]
  change atBit (copies block0 (2*m) (east0 false (guard false (padTo m n)))) (6*(2*m)+46+k)=_
  rw [atSuffix,p,lastOnly,Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,wall]
  dsimp [k]
  omega

theorem tails {x y : Row} {b : Int} (a : ∀j≥b,x j=y j) (t : Nat) :
    ∀j≥b+↑t,run x t j=run y t j := by
  induction t with
  | zero => simpa [run] using a
  | succ t ih =>
    intro j l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem sameEast {m p n k : Nat} (h : m+k≤n) (e : p+k≤n) :
    east (lane m n) (wall n) k=east (lane p n) (wall n) k := by
  have a : ∀j≥(↑(wall n):Int)-↑k,lane m n j=lane p n j := by
    intro j l
    by_cases z : j≤↑(wall n)
    · rw [tailBit (by omega : m≤n) j (by unfold wall at l;omega) z,
        tailBit (by omega : p≤n) j (by unfold wall at l;omega) z]
    rw [lane,lane,field,field,boundary (by omega : m≤n),boundary (by omega : p≤n),
      if_neg z,if_neg z]
  exact funext fun t => funext fun i => tails a t _ (by omega)

end Rule30.WriteChain.Halo
