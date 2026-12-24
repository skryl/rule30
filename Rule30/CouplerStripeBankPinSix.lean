import Rule30.CouplerStripeBankPinPhase

/-! A 16-tick return for all six-bit idle words, checked without testing any live input or setting any of the bits to the west. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Pin

private theorem cycles : ∀v : Fin 64, Dock.ticks (64+v.val) 16=64+v.val := by
  decide +kernel

private theorem word : ∀v : Fin 64,∀j : Fin 7,
    (64+v.val).testBit j.val=if j.val<6 then v.val.testBit j.val else true := by
  decide +kernel

theorem six (x : Row) : Aligned x 15 6 := by
  let v : Fin 64 := ⟨Center.Reverse.word x 4 6,Center.Reverse.short ..⟩
  have g : Dock.represents (Stripe.offset (idle x) 5) (64+v.val) := by
    intro j
    rw [Stripe.offset,show (-1:Int)+↑j+5=4+↑j by omega]
    by_cases a : j<7
    · have d := word v ⟨j,a⟩
      dsimp only at d
      rw [d,idle]
      by_cases e : j<6
      · rw [if_pos e,if_pos (by omega)]
        exact Center.word_bit _ _ e
      rw [if_neg e,if_neg (by omega),decide_eq_true (by omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show 64+v.val<2^7 by omega) (Nat.pow_le_pow_right (by decide) (by omega))),
      idle,if_neg (by omega),decide_eq_false (by omega)]
  have e := g.later 16
  rw [cycles] at e
  intro i l
  have q := (e (i-4).toNat).symm.trans (g (i-4).toNat)
  simp only [ray,Stripe.offsetRun,Stripe.offset] at q
  unfold range at l
  rw [show (-1:Int)+↑(i-4).toNat+↑(16:Nat)+5=i+↑(16:Nat) by omega,
      show (-1:Int)+↑(i-4).toNat+5=i by omega] at q
  exact q.trans (if_pos l.2)

end Pin

end Rule30.WriteChain.Bank
