import Rule30.TrackSignalLow

namespace Rule30.TrackSignal
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Fourteen actual taps suffice at any authenticated command.
Both samples belong to the same Rule 30 orbit. The reference
depends on the clock and rank, never the answer or tape length. -/
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Ruler (frame)

def reference (c : Clock) (j : Nat) := c.offset (age j []) (j+15)
def agrees (c : Clock) (j : Nat) (x y : Row) :=
  (List.range 14).all fun r => x (c.tap (j+(r+1)))==y (c.tap (j+(r+1)))

theorem checked (c : Clock) (j : Nat) (x y : Row) :
    agrees c j x y=true ↔ ∀ r, r<14 → x (c.tap (j+(r+1)))=y (c.tap (j+(r+1))) := by
  simp [agrees,List.all_eq_true]

theorem offset (c : Clock) (t j : Nat) (w : Word) (a : c.E+t=age j w) :
    t+2^(j+15)*(c.E+1)=reference c j+2^(j+1)*body w := by
  have h := c.offset_age (age j []) (j+15)
  have z : age j w=age j []+2^(j+1)*body w := by
    rw [age,age,Queue.Binary.body,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add]
    omega
  unfold reference
  omega

variable {c : Clock} {t j : Nat} {w : Word}

theorem below (a : c.E+t=age j w) {r n : Nat} (l : r<14)
    (e : body w=2^r*(2*n+1)) :
    Rightmost (c.row t) (c.row (reference c j)) (c.tap (j+(r+1))) := by
  have f := offset c t j w a
  have d : 2^(j+1)*body w=2^(j+(r+1))*(2*n+1) := by
    rw [e,←Nat.mul_assoc,←Nat.pow_add,show j+1+r=j+(r+1) by omega]
  rw [d] at f
  have v := c.decreasing (show j+(r+1)<j+15 by omega)
  constructor
  · rw [←c.periodic t (j+15) (c.E+1) _ v,f,c.stride,
        decide_eq_true (show (2*n+1)%2=1 by omega),Bool.xor_true]
    simp
  intro i h
  rw [←c.periodic t (j+15) (c.E+1) _ (Int.lt_trans v h),f,c.periodic _ _ _ i h]

theorem vacant (a : c.E+t=age j []) :
    ∀ i>c.tap (j+15), c.row t i=c.row (reference c j) i := by
  have f := offset c t j [] a
  rw [Queue.Binary.body,Nat.mul_zero,Nat.add_zero (reference c j)] at f
  intro i h
  rw [←c.periodic t (j+15) (c.E+1) i h,f]

theorem exact (a : c.E+t=age j w) (h : Legal w) (s : Nat) :
    agrees c j (frame (c.row t) s) (frame (c.row (reference c j)) s)=true ↔ w=[] := by
  rw [checked]
  constructor
  · intro g
    by_cases p : w=[]
    · exact p
    obtain ⟨r,n,l,e⟩ := low h p
    exact ((Ruler.front (below a l e) s).1 (g r l)).elim
  rintro rfl r l
  have v := c.decreasing (show j+(r+1)<j+15 by omega)
  apply Ruler.same _ _ _ (Int.le_refl _)
  exact fun i h => vacant a i (Int.lt_of_lt_of_le v h)

end Rule30.TrackSignal
