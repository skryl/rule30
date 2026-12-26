import Rule30.SuccinctCode
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerBalanceSelect

/-! A random access printer for the operand side of the paired-charge
machine. Reading one site requires at most one lookup in the operand,
with no dependence on the operand's population count. -/
namespace Rule30.Succinct.Charge
open LampStop.Carrier29
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product
set_option Elab.async false
set_option maxHeartbeats 2200000

def slots (w : Word) : Word :=
  .join (.join (.copies (42*w.width) (.lit [true])) (.copies 133 w)) (.zeros (28*w.width))

theorem layout (w : Word) : (slots w).expand=Balance.pins w.expand := by
  rw [slots,Balance.pins,Word.length,Word.expand,Word.expand,Word.zeros_expand,
    Word.expand,Word.expand,Word.expand]
  have a (n : Nat) : (List.replicate n [true]).flatten=List.replicate n true := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_succ];rfl
  rw [a]
  rfl

theorem span (w : Word) : (slots w).width=203*w.width := by
  rw [←Word.length,layout,Balance.length,Word.length]

theorem one (v : List Bool) (p j : Nat) (h : j<715*v.length) :
    cells v p j=(word (v[j/715]'(by omega)) (p+5*(j/715))).testBit (j%715) := by
  induction v generalizing j p with
  | nil => simp at h
  | cons b v ih =>
    rw [cells]
    rw [List.length_cons] at h
    split
    next l =>
      simp only [Nat.div_eq_of_lt l,List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero,
        Nat.mod_eq_of_lt l]
    next l =>
      rw [ih _ _ (by omega)]
      simp only [show j/715=(j-715)/715+1 by omega,List.getElem_cons_succ]
      rw [
        show p+5+5*((j-715)/715)=p+5*((j-715)/715+1) by omega,
        show (j-715)%715=j%715 by omega]

def block (w : Word) (j : Nat) :=
  (word ((slots w).bit (j/715)) (23+5*(j/715))).testBit (j%715)

theorem atSlot (w : Word) (j : Nat) (l : j<715*(203*w.width)) :
    cells (Balance.pins w.expand) 23 j=block w j := by
  have a : j/715<(slots w).width := by rw [span];omega
  rw [←layout,one _ _ _ (by rw [Word.length];omega),block,Word.in_range _ _ a]

def size (w : Word) := 715*(203*w.width)
def eastern (w : Word) (b : Bool) (j : Nat) :=
  if j<size w then block w (size w-1-j) else tip b (j-size w)

theorem eastAt (w : Word) (b : Bool) (j : Nat) :
    LampStop.Carrier29.board b (Balance.pins w.expand) (-1+↑j-↑(size w))=eastern w b j := by
  rw [LampStop.Carrier29.board,eastern]
  by_cases h : j<size w
  · rw [if_pos h,if_neg (by omega),show ((-2:Int)-(-1+↑j-↑(size w))).toNat=size w-1-j by omega,
      atSlot _ _ (by unfold size at *;omega)]
  rw [if_neg h,if_pos (by omega),show ((-1:Int)+↑j-↑(size w)+1).toNat=j-size w by omega]

end Rule30.Succinct.Charge
