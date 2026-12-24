import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkRoute

/-! A separate third pin survives the demultiplexer. Through ray
29 the two added high cells and the third input no longer affect
any output by tick 36. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
open Carrier (ray Agree)
open Clock (Returns)

def program (q r s : Bool) := code q r+0x2400+65536*s.toNat

def device (q r s : Bool) := tape (program q r s)

def get (q r s : Bool) (i t : Nat) := ray (device q r s) t i

def nearBit (q r : Bool) := q && r
def farBit (q r : Bool) := (!q) && r

theorem literal (q r s : Bool) :
    device q r s 3=q ∧ device q r s 8=r ∧ device q r s 16=s := by
  cases q <;> cases r <;> cases s <;> decide +kernel

theorem finite (q r s : Bool) (i : Int) (l : i<0 ∨ 16<i) : device q r s i=false := by
  rw [device,tape]
  split
  · rfl
  apply Nat.testBit_lt_two_pow
  have f : program q r s<2^17 := by cases q <;> cases r <;> cases s <;> decide
  exact Nat.lt_of_lt_of_le f (Nat.pow_le_pow_right (by decide) (by omega))

theorem fixed (q r s a b c : Bool) (i : Int) (e : i≠3) (f : i≠8) (g : i≠16) :
    device q r s i=device a b c i := by
  by_cases l : i<0 ∨ 16<i
  · rw [finite _ _ _ i l,finite _ _ _ i l]
  have h : ∀u v w : Bool,∀j : Fin 16,j.val≠3 → j.val≠8 →
      device u v w j.val=device false false false j.val := by decide +kernel
  have z (u v w : Bool) : device u v w i=device false false false i := by
    rw [show i=↑i.toNat by omega]
    exact h u v w ⟨i.toNat,by omega⟩ (by simp;omega) (by simp;omega)
  exact (z q r s).trans (z a b c).symm

theorem gate (q r s : Bool) : Agree 8 (device q r s) (input q r) := by
  have g : word (program q r s) 0 9=word (code q r) 0 9 := by
    cases q <;> cases r <;> cases s <;> decide +kernel
  intro i l
  simpa only [ray,Rule30.run,Int.natCast_zero,Int.sub_zero,device,input] using same g i l

theorem joined (q r s : Bool) {t : Nat} (l : 36≤t) :
    Agree 29 (ray (device q r s) t) (ray (input q r) t) := by
  have g : word (program q r s) 36 30=word (code q r) 36 30 := by
    cases q <;> cases r <;> cases s <;> decide +kernel
  exact common (same g) l

theorem route (q r s : Bool) (k : Nat) :
    get q r s 3 (tick k)=q ∧ get q r s 8 (tick k)=nearBit q r ∧
    get q r s 29 (tick k)=farBit q r := by
  have h := joined q r s (show 36≤tick k by unfold tick;omega)
  have a := Fork.route q r k
  exact ⟨(h _ (by decide)).trans a.1,(h _ (by decide)).trans a.2.1,
    (h _ (by decide)).trans a.2.2⟩

theorem location (q a b : Bool) (t : Nat) (l : 36≤t) :
    Address (device q false a) (device q true b) t (address q) := by
  have g : address q≤29 := by cases q <;> decide
  have u := joined q false a l
  have v := joined q true b l
  have b := controlled q t (by omega)
  refine ⟨fun j e => (u _ (by omega)).trans ((b.1 _ e).trans (v _ (by omega)).symm),?_⟩
  rw [u _ g,v _ g]
  exact b.2

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple
