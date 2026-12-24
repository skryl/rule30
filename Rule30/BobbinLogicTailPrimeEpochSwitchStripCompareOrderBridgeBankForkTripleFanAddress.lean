import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanOrbit

/-! From the exact checkpoint derive a period-16 prefix and
a period-32 extension. The extra cell is exactly the rank
selected by the generic bounded search. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
open Carrier (ray)
open Clock (Returns)
open Plan.Packed (ones ones_bit)
set_option maxRecDepth 4000
set_option maxHeartbeats 1100000

theorem read (t k : Nat) (l : k<87868) :
    (frame checkpoint t).testBit k=ray base (176768+t) k := by
  rw [checkpoint,compose,value _ _ _ l]
  rfl

theorem extract : verified checkpoint=true ∧ ∀r s : Bool,pass checkpoint r s=true := by
  have h := confirmed
  simp only [computed,check,Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1,?_⟩
  intro r s
  cases r <;> cases s
  · exact h.1.1.1.2
  · exact h.1.2
  · exact h.1.1.2
  exact h.2

theorem conditions : low checkpoint 16=low checkpoint 0 ∧
    frame checkpoint 32=frame checkpoint 0 ∧ high checkpoint 16≠high checkpoint 32 := by
  have h := extract.1
  simpa only [verified,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] using h

private theorem lower {x y k : Nat} (g : x &&& ones 87867=y &&& ones 87867) (l : k<87867) :
    x.testBit k=y.testBit k := by
  have e := congrArg (fun z : Nat => z.testBit k) g
  simpa only [Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true] using e

private theorem returnPrefix {x : Row} (root : Clock.Root x) (v t p : Nat)
    (a : low v p=low v 0)
    (f : ∀u k : Nat, k<87868 → (frame v u).testBit k=ray x (t+u) k) :
    Returns x 87866 t p := by
  intro j h
  by_cases e : j<0
  · exact ((root.after _).blank _ e).trans ((root.after _).blank _ e).symm
  have g := lower (x:=frame v p) (y:=frame v 0) a (by omega : j.toNat<87867)
  rw [f _ _ (by omega),f _ _ (by omega),Int.toNat_of_nonneg (by omega : 0≤j)] at g
  exact g

private theorem returnFull {x : Row} (root : Clock.Root x) (v t p : Nat)
    (a : frame v p=frame v 0)
    (f : ∀u k : Nat, k<87868 → (frame v u).testBit k=ray x (t+u) k) :
    Returns x 87867 t p := by
  intro j h
  by_cases e : j<0
  · exact ((root.after _).blank _ e).trans ((root.after _).blank _ e).symm
  have g := congrArg (fun w : Nat => w.testBit j.toNat) a
  simp only [f _ _ (by omega : j.toNat<87868),Int.toNat_of_nonneg (by omega : 0≤j),
    Nat.add_zero] at g
  exact g

theorem prefixCycle : Returns base 87866 176768 16 :=
  returnPrefix initial checkpoint 176768 16 conditions.1 read

theorem fullCycle : Returns base 87867 176768 32 :=
  returnFull initial checkpoint 176768 32 conditions.2.1 read

theorem known : site 0=87867 := by
  have g := conditions.2.2
  rw [high,high,read _ _ (by decide),read _ _ (by decide)] at g
  exact (target 0).found (positive 0) (s:=176768) prefixCycle (Ne.symm g)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Packed
