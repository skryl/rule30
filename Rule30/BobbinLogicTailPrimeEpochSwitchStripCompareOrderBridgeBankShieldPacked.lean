import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldUniform

/-! Independent packed computation of the one-defect clock.
Only the arbitrary source-free prefix is used to locate the taps. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (Agree ray background)
open Clock (Returns)
open Plan.Packed (bit join_left join_right update update_bit ones ones_bit)

def drive (t : Nat) : Nat := if t%4<2 then 0 else 1

def pack : Nat → Nat
  | 0 => 0
  | t+1 => Plan.Packed.update 1 (Plan.Packed.join 1 2 (drive t) (pack t))

private theorem edge (t : Nat) (i : Nat) (l : i<2) :
    ray seed t (↑i-1)=(drive t).testBit i := by
  have f : ∀r : Fin 4,∀j : Fin 2,
      ray background r.val (↑j.val-1)=(drive r.val).testBit j.val := by decide +kernel
  have a (t : Nat) : ray background t=ray background (t%4) := by
    have e := Carrier.add background (4*(t/4)) (t%4)
    rw [Bank.period,show 4*(t/4)+t%4=t by omega] at e
    exact e
  rw [defect.1.after _ _ (by omega),a,show drive t=drive (t%4) by simp [drive]]
  exact f ⟨t%4,by omega⟩ ⟨i,l⟩

theorem packed (t i : Nat) : ray seed t (↑i+1)=(pack t).testBit i := by
  induction t generalizing i with
  | zero =>
    rw [show ray seed 0=seed by funext j;simp [ray,Rule30.run],seed,if_neg (by omega),pack]
    simp
  | succ t ih =>
    let z := Plan.Packed.join 1 2 (drive t) (pack t)
    have a (j : Nat) : ray seed t (↑j-1)=z.testBit j := by
      by_cases b : j<2
      · have g := join_left (L:=1) (j:=0) (x:=drive t) (y:=pack t) (by decide) b
        simp only [bit,Nat.one_mul,Nat.add_zero] at g
        exact (edge _ _ b).trans g.symm
      have g := join_right (L:=1) (j:=0) (i:=j) (x:=drive t) (y:=pack t) (n:=2) (by omega)
      simp only [bit,Nat.one_mul,Nat.add_zero] at g
      rw [show (↑j:Int)-1=↑(j-2:Nat)+1 by omega,ih]
      exact g.symm
    have e := update_bit (L:=1) (i:=i) (j:=0) z
    simp only [bit,Nat.one_mul,Nat.add_zero] at e
    rw [Carrier.advance,show (↑i:Int)+1-2=↑i-1 by omega,
      show (↑i:Int)+1-1=↑(i+1:Nat)-1 by omega,show (↑i:Int)+1=↑(i+2:Nat)-1 by omega]
    exact (show localRule (ray seed t (↑i-1)) (ray seed t (↑(i+1:Nat)-1))
        (ray seed t (↑(i+2:Nat)-1))=(Plan.Packed.update 1 z).testBit i by rw [a,a,a,e])

theorem matched (n t p : Nat) (e : p%4=0)
    (h : pack (t+p) &&& ones n=pack t &&& ones n) : Returns seed n t p := by
  intro j b
  by_cases a : j≤0
  · rw [defect.1.after _ _ a,defect.1.after _ _ a,Nat.add_comm,
      show p=4*(p/4) by omega,Carrier.add,Bank.period]
  have v := congrArg (fun m : Nat => m.testBit (j-1).toNat) h
  simp only [Nat.testBit_and,ones_bit,decide_eq_true (by omega : (j-1).toNat<n),
    Bool.and_true] at v
  rw [show j=↑(j-1).toNat+1 by omega,packed,packed]
  exact v

theorem firstPass : Returns seed 29 32 4 :=
  matched 29 32 4 (by decide) (by decide +kernel)

theorem secondPass : Returns seed 117 152 8 :=
  matched 117 152 8 (by decide) (by decide +kernel)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
