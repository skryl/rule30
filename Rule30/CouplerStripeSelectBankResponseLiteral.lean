import Rule30.CouplerStripeSelectBankResponseOperation

/-! Two ordinary initial rows differ only at the sending tap.
The first emission uses exactly that literal bit. The eastern suffix
after four fixed cells is arbitrary and common to both settings. -/
namespace Rule30.WriteChain.Select.Bank.Response
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word prepare)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)

def row (n : Nat) (w : Word) (y : Row) (z : Bool) : Row := fun i =>
  if i<tap n then prepare n w i else
  if i=tap n then z else
  if i≤↑(tap n)+4 then decide (i≤↑(tap n)+2) else y i

theorem zero (x : Row) : ray x 0=x := by funext j;simp [ray,Rule30.run]

theorem source (n : Nat) (w : Word) (y : Row) (z : Bool) :
    installed (row n w y z) 0 n w z := by
  have h := Rule30.WriteChain.Bank.Degree.start n w
  have k := h.1
  rw [zero] at k
  rw [installed,zero]
  refine ⟨?_,?_,?_⟩
  · intro j l
    rw [row,if_pos (by omega),k _ l]
  · rw [row,if_neg (by omega),if_pos rfl]
  rw [row,if_neg (by omega),if_neg (by omega),if_pos (by omega),decide_eq_true (by omega)]

theorem marker (x : Row) (j : Int) (a : x (j+1)=true) (b : x (j+2)=true)
    (c : x (j+3)=false) (d : x (j+4)=false) : flag x j 0 := by
  rw [flag,memory,Carrier.advance,Carrier.advance,zero,
    show j+3-2=j+1 by omega,show j+3-1=j+2 by omega,
    show j+4-2=j+2 by omega,show j+4-1=j+3 by omega,a,b,c,d]
  rfl

theorem launchBit (n : Nat) (w : Word) (y : Row) (z : Bool) :
    Relay.Fire (row n w y z) (tap n) 0 z := by
  have h := source n w y z
  apply Relay.fire (Quartet.installedEngine h).source (Nat.le_refl _) _ h.2.1
  apply marker
  all_goals
    rw [row,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    simp

theorem patch (n : Nat) (w : Word) (y : Row) :
    (∀z,row n w y z (tap n)=z) ∧
      (∀i : Int,i≠↑(tap n) → row n w y false i=row n w y true i) ∧
      ∀z (i : Int),(i≤0 → row n w y z i=Carrier.background i) ∧
        (↑(tap n)+4<i → row n w y z i=y i) := by
  refine ⟨fun z => ?_,fun i l => ?_,fun z i => ⟨fun l => ?_,fun l => ?_⟩⟩
  · rw [row,if_neg (by omega),if_pos rfl]
  · rw [row,row,if_neg l,if_neg l]
  · have b : 1<tap n := Strip.Head.Train.Compare.Order.Bridge.Bank.inside
      Strip.Head.Train.Compare.Order.Bridge.Bank.defect _
    rw [row,if_pos (by omega)]
    exact (Rule30.WriteChain.Bank.Degree.ends n w).1 _ l
  rw [row,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

end Rule30.WriteChain.Select.Bank.Response
