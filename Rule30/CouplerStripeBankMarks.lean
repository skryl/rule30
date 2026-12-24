import Rule30.CouplerStripeBankOrder

/-! Two remote highs on the six-periodic auxiliary row. For the physical encoder put the first and second addresses in even and odd numbered slots so they never overlap. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def anchor (w n : Nat) : Int := 34+12*↑(2^w*(n+1):Nat)
def initial (w a b : Nat) := Dock.field (program w a b) 0
def left (w a : Nat) := anchor w (2*a)
def right (w b : Nat) := anchor w (2*b+1)

theorem aligned (w n : Nat) : (anchor w n-10)%6=0 := by unfold anchor;omega

theorem gap {w : Nat} (p : 2≤w) {i j : Nat} (l : i<j) :
    anchor w i+48≤anchor w j := by
  have g : 4≤2^w := Nat.pow_le_pow_right (by decide : 0<2) p
  have r := Nat.mul_le_mul_left (2^w) (show i+1+1≤j+1 by omega)
  rw [Nat.mul_succ (2^w) (i+1)] at r
  unfold anchor
  omega

theorem separate {w : Nat} (p : 2≤w) (a b : Nat) :
    left w a+48≤right w b ∨ right w b+48≤left w a := by
  by_cases u : a≤b
  · exact Or.inl (gap p (by omega : 2*a<2*b+1))
  exact Or.inr (gap p (by omega : 2*b+1<2*a))

theorem far {w : Nat} (p : 2≤w) (n : Nat) : 82≤anchor w n := by
  have g : 4≤2^w := Nat.pow_le_pow_right (by decide : 0<2) p
  have r := Nat.mul_le_mul_left (2^w) (show 1≤n+1 by omega)
  unfold anchor
  omega

theorem marks (w a b : Nat) (i : Int) (l : 10<i) :
    initial w a b i=
      if i=anchor w a ∨ i=anchor w b+1 then true else Dock.background i := by
  rw [initial,Dock.cell _ _ _ (by rw [Dock.originAt];omega)]
  rw [Dock.originAt]
  simp only [program,Dock.code,Dock.pair,Dock.background,Stripe.offset,Duplex.carrier,anchor]
  by_cases u : (i-10)%12=0
  · rw [if_pos (by omega),if_neg (by omega)]
    split <;> rw [Bool.eq_iff_iff] <;> simp <;> omega
  rw [if_neg (by omega)]
  by_cases v : (i-10)%12=1
  · rw [if_pos (by omega)]
    by_cases e : ((i-10)/12).toNat=0
    · rw [if_pos (by omega),if_neg (by omega)]
      simp;omega
    rw [if_neg (by omega)]
    split <;> rw [Bool.eq_iff_iff] <;> simp <;> omega
  rw [if_neg (by omega),if_neg (by omega)]

end Rule30.WriteChain.Bank
