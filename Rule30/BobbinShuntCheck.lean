import Rule30.BobbinShuntCard

/-! Four stages times four inputs. The same two highs will deliver both targets for all four substitutions. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem checked (i : Index) (c : Pair) :
    spot i c false (low i) (data i c).2=true ∧
    spot i c true (high i) (data i c).1=true ∧
    spot i c false (loWriter i c) true=true ∧
    spot i c true (hiWriter i c) true=true ∧
    amount i c false (loWriter i c)+child (kind i c false)=low (i+1)+(data i c).2.toNat ∧
    amount i c true (hiWriter i c)+child (kind i c true)+1=
      high (i+1)+(data i c).2.toNat+(data i c).1.toNat := by
  have f : ∀j : Index, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases c with ⟨a,b⟩
  rcases f i with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;> decide +kernel


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
