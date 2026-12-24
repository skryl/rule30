import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldSync

/-! The decisions at one downstream XOR gate separate the whole
loaded word. The window is one reference period and works on every
orbit with that input, regardless of any other data to the east. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (Agree ray)

variable {x y : Row} {t n u : Nat} {w z : Nat → Bool} {q b : Bool}

theorem sourceRef (h : installed x t n w q) (l : delay n≤u) :
    source x (t+u) (gate n)=source seed (align t n w q+u) (gate n) :=
  reached (start h) l _ (by unfold gate;omega)

theorem sourceCycle (h : installed x t n w q) (l : delay n≤u) :
    source x (t+(u+period n)) (gate n)=source x (t+u) (gate n) := by
  have f := (found n).2.1
  rw [sourceRef h (by omega),sourceRef h l,source,source,←Nat.add_assoc,
    again (n:=n) (by unfold delay at l;omega) _ (by unfold gate;omega)]

theorem cycle (h : installed x t n w q) (u : Nat) :
    Agree (↑(tap n)) (ray x (t+(u+period n))) (ray x (t+u)) := by
  rw [period,double,←Nat.add_assoc,Nat.add_assoc t]
  intro j l
  by_cases a : j=↑(tap n)
  · subst j
    rw [←Nat.add_assoc u]
    change get x t n (u+span n+span n)=get x t n u
    rw [flips h (u+span n),flips h u,Bool.not_not]
  rw [←Nat.add_assoc u,←Nat.add_assoc t,unchanged h (u+span n) _ (by omega),
    ←Nat.add_assoc,unchanged h u _ (by omega)]

theorem repeatLow (h : installed x t n w q) (k : Nat) :
    Agree (↑(tap n)) (ray x (t+period n*k)) (ray x t) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact fun i l => (cycle h (period n*k) i l).trans (ih i l)

def sameWrites (x y : Row) (t n s : Nat) :=
  ∀u : Nat,u<period n → source x (t+(s+u)) (gate n)=source y (t+(s+u)) (gate n)

theorem repeatWrites (hx : installed x t n w q) (hy : installed y t n z b)
    {s : Nat} (l : delay n≤s) (h : sameWrites x y t n s) (u : Nat) :
    source x (t+(s+u)) (gate n)=source y (t+(s+u)) (gate n) := by
  have p := length n
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases e : u<period n
    · exact h _ e
    rw [show s+u=s+(u-period n)+period n by omega,
      sourceCycle hx (by omega),sourceCycle hy (by omega)]
    exact ih _ (by omega)

theorem distinguish (hx : installed x t n w q) (hy : installed y t n z b)
    {s : Nat} (l : delay n≤s) (h : sameWrites x y t n s) :
    q=b ∧ ∀i : Nat,i<n → w i=z i := by
  have d := later n
  have p := length n
  let k := period n*s
  have a : s≤k := by
    have u := Nat.mul_le_mul_right s p
    unfold k
    omega
  have g : samePair x y (t+k) (t+k) (↑(gate n)-2) (gate n) := by
    intro i r
    have f := repeatWrites hx hy l h (k+i-s)
    rw [show s+(k+i-s)=k+i by omega] at f
    rw [Nat.add_assoc,show (↑(gate n):Int)-2+1=↑(stop n) by unfold gate;omega,
      locked hx (by omega),locked hy (by omega)]
    exact ⟨f,rfl⟩
  have e (j : Nat) (r : j≤tap n) : ray x t j=ray y t j := by
    have v := g.recover (by unfold gate;omega) j (by unfold gate;omega) (by omega)
    exact ((repeatLow hx s _ (by omega)).symm.trans v).trans (repeatLow hy s _ (by omega))
  refine ⟨hx.2.1.symm.trans ((e _ (by omega)).trans hy.2.1),?_⟩
  intro i c
  have f : tap i<tap n := taller defect c
  exact (lower hx i c).symm.trans ((e _ (by omega)).trans (lower hy i c))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
