import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicInput

/-!
Following the multiplexer immediately with the same command gives
a new conditional operation. When eastern pin 2 is set, it takes
the NAND of the selected value and eastern pin 5. In particular
both first-stage operands high force this enable pin.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def selected (w : Nat) := transfer six (prepare w)

def afterSix : Nat := 0x14908098008480941c0080881480809000908018140080801c0080801400809
def active : Nat := 0x80000000008000000000000000000000800000000080000000000000
def enabled : Nat := 0x4000000000000000c0000080400000000000000040000000c0000000400000

theorem checkSix : check six afterFour afterSix=ones side := by decide +kernel
theorem checkEnable : check six active enabled=ones side := by decide +kernel

theorem secondDomain (w : Nat) : accepts afterSix (selected w)=true :=
  transition checkSix (domain w)

theorem low (w i : Nat) (l : i<8) : (w%256).testBit i=w.testBit i := by
  rw [show 256=2^8 from rfl,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem activate (w : Nat) (a : (prepare w).testBit 0=true) (b : (prepare w).testBit 4=true) :
    (selected w).testBit 2=true := by
  have f : ∀i : Fin 256,afterFour.testBit i.val=true → i.val.testBit 0=true →
      i.val.testBit 4=true → active.testBit i.val=true := by decide +kernel
  have t : ∀i : Fin 256,enabled.testBit i.val=true → i.val.testBit 2=true := by decide +kernel
  have h : accepts active (prepare w)=true :=
    f ⟨prepare w%256,by omega⟩ (domain w)
      ((low _ _ (by decide)).trans a) ((low _ _ (by decide)).trans b)
  rw [←low _ _ (by decide)]
  exact t ⟨selected w%256,by omega⟩ (transition checkEnable h)

def nand (a b : Bool) := !(a && b)

/-- The remaining modes also use only the live eastern word. -/
def action (w : Nat) :=
  if w.testBit 2 then nand (w.testBit 0) (w.testBit 5)
  else if w.testBit 0 then !w.testBit 3
  else !w.testBit 7 || w.testBit 3 || w.testBit 5

theorem checkAction : ∀v : Fin 256,afterSix.testBit v.val=true → call six v.val=action v.val := by
  decide +kernel

theorem actionAt (w : Nat) : call six (selected w%256)=action (selected w) := by
  have p := checkAction ⟨selected w%256,by omega⟩ (secondDomain w)
  refine p.trans ?_
  dsimp only [action]
  rw [low _ _ (by decide),low _ _ (by decide),low _ _ (by decide),
    low _ _ (by decide),low _ _ (by decide)]

theorem fires (w : Nat) (e : (selected w).testBit 2=true) :
    call six (selected w%256)=nand ((selected w).testBit 0) ((selected w).testBit 5) := by
  rw [actionAt,action,if_pos e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
