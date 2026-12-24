import Rule30.CouplerStripeSelectRearmCycle

/-! A twenty-cell mark determines the eight cells just west
of the control for the next six ticks. Its five intermediate
phases differ from both the launch window and the blank gap. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
open Plan.Packed (pack pack_bit)

def nearby (x : Row) (j : Int) := pack (fun i => x (j-8+↑i)) 8

def shade (f : Bool) (k : Nat) := ((evolve (tag f) k) >>> (12-2*k))%2^8

theorem shades (f : Bool) (i : Fin 7) :
    shade f i.val≠0 ∧ (shade f i.val=122 ↔ i.val=0 ∨ i.val=6) := by
  decide +revert +kernel

variable {x : Row} {i : Int} {f : Bool}

theorem mark.next (h : mark x i f) (k : Nat) (u : k≤6) :
    nearby (right x k) (i-2*↑k)=shade f k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [nearby,pack_bit,shade,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases e : j<8
  · rw [show i-2*↑k-8+↑j=i-20+↑(12-2*k+j:Nat) by omega,
      sound h k _ (by omega)]
  rw [decide_eq_false e]
  rfl

theorem mark.current (h : mark x i f) : nearby x i=122 := by
  have a := h.next 0 (by decide)
  rw [Switch.Register.start,show i-2*↑(0:Nat)=i by omega] at a
  exact a.trans ((shades f ⟨0,by decide⟩).2.mpr (.inl rfl))

theorem quiet (x : Row) (i : Int) (h : ∀j,i-8≤j → j<i → x j=false) :
    nearby x i=0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [nearby,pack_bit]
  by_cases u : k<8
  · rw [h _ (by omega) (by omega),Bool.and_false]
    simp
  rw [decide_eq_false u,Bool.false_and]
  simp

end Rule30.WriteChain.Select.Rearm
