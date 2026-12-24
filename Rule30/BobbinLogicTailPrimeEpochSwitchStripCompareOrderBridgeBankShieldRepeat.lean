import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldLiterals

/-! An XOR shift at the receiving site persists. When the target
is a tap it flips on every scheduled visit, irrespective of the
eastern context. In particular the rank zero program drives both
values of the same rank one target on alternate visits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (ray)

variable {x : Row} {t n u : Nat} {w : Nat → Bool} {q : Bool}

theorem difference (h : installed x t n w q) (l : delay n≤u) (v : Nat) :
    (ray x (t+(u+v)) (gate n) ^^ ray seed (align t n w q+(u+v)) (gate n))=
      (ray x (t+u) (gate n) ^^ ray seed (align t n w q+u) (gate n)) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [show t+(u+(v+1))=t+(u+v)+1 by omega,
      show align t n w q+(u+(v+1))=align t n w q+(u+v)+1 by omega,
      driven h (by omega),Carrier.advance,
      show (↑(gate n):Int)-1=↑(stop n) by unfold gate;omega,
      guard n _ (by unfold delay at l;omega),localRule,Bool.false_or,source,
      show ∀r s z : Bool,((r ^^ z) ^^ (z ^^ s))=(r ^^ s) by decide]
    exact ih

theorem alternating (h : installed x t n w q) (e : gate n=tap (n+1)) (l : delay n≤u) :
    ray x (t+(u+period n)) (gate n)=(!ray x (t+u) (gate n)) := by
  have a : waitAt n≤align t n w q+u := by unfold delay at l;omega
  have f := (clock defect (n+1)).flip _ a
  change ray seed (align t n w q+u+period n) (tap (n+1))=
    (!ray seed (align t n w q+u) (tap (n+1))) at f
  have z := difference h l (period n)
  rw [Nat.add_assoc (align t n w q),←e] at f
  exact (show ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → b=(!d) → a=(!c) by decide) _ _ _ _ z f

theorem everyVisit (h : installed x t n w q) (e : gate n=tap (n+1)) (k : Nat) :
    ray x (visit t n w (k+1)) (gate n)=(!ray x (visit t n w k) (gate n)) := by
  rw [spaced,visit,Nat.add_assoc]
  exact alternating h e (by omega)

theorem firstPair (h : installed x t 0 w q) (k : Nat) :
    let s := visit t 0 w k
    t+1632+8*k≤s ∧ s<t+1640+8*k ∧
      ray x s 117=false ∧ ray x s 116=(q ^^ decision t 0 w) ∧
      ray x (s+1) 118=(ray x s 118 ^^ (q ^^ decision t 0 w)) ∧
      ray x (s+8) 118=(!ray x s 118) := by
  have a := uniform h k
  have b := everyVisit h (firstGate.trans secondRank.symm) k
  dsimp only at a ⊢
  rw [firstGate] at a
  rw [firstGate,spaced] at b
  refine ⟨?_,?_,a.1,a.2.1,a.2.2,b⟩
  all_goals
    have c := (timely (possible t 0 w)).1
    change choose t 0 w<8 at c
    rw [visit,firstDelay,show period 0=8 by rfl]
    omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
