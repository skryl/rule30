import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRelayLift

/-! With the earlier word held fixed, the last two tap values
cycle through all four possibilities. The lower complements at each
turn. The upper complements after two turns. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
open Carrier (Agree ray)

def slot (w : Nat → Bool) (n : Nat) (q : Bool) (i : Nat) := if i<n then w i else q

def position (t n : Nat) (w : Nat → Bool) (q r : Bool) :=
  Shield.align t (n+1) (slot w n q) r

def advance (t n : Nat) (w : Nat → Bool) (q r : Bool) :=
  record seed (position t n w q r+span n) (n+1)

variable (t n : Nat) (w : Nat → Bool) (q r : Bool)

theorem large : ready seed (n+1)≤position t n w q r := by
  have a := enough t (n+1) (slot w n q)
  unfold position Shield.align
  split <;> omega

theorem labels :
    record seed (position t n w q r) (n+1)=r ∧
    record seed (position t n w q r) n=q ∧
    ∀i : Nat,i<n → record seed (position t n w q r) i=w i := by
  obtain ⟨x,h⟩ := Shield.possible t (n+1) (slot w n q) r
  have a : Agree (↑(tap (n+1))) (ray x t) (ray seed (position t n w q r)) := Shield.start h
  have g := lower h n (Nat.lt_succ_self n)
  rw [slot,if_neg (Nat.lt_irrefl n)] at g
  have z : tap n<tap (n+1) := taller defect (Nat.lt_succ_self _)
  refine ⟨(a _ (by omega)).symm.trans h.2.1,(a _ (by omega)).symm.trans g,?_⟩
  intro i l
  have f : tap i<tap n := taller defect l
  have e := lower h i (by omega)
  rw [slot,if_pos l] at e
  exact (a _ (by omega)).symm.trans e

theorem moved :
    record seed (position t n w q r+span n) n=(!q) ∧
    ∀i : Nat,i<n → record seed (position t n w q r+span n) i=w i := by
  have a := (labels t n w q r).2
  have g := Nat.le_trans (settled defect (Nat.le_succ n)) (large t n w q r)
  refine ⟨((clock defect n).flip _ g).trans (congrArg Bool.not a.1),?_⟩
  intro i l
  have f := taller defect l
  exact ((clock defect n).prior.later g _ (by unfold tap;omega)).trans (a.2 _ l)

theorem next :
    Agree (↑(tap (n+1))) (ray seed (position t n w q r+span n))
      (ray seed (position t n w (!q) (advance t n w q r))) := by
  have a := moved t n w q r
  have b := labels t n w (!q) (advance t n w q r)
  intro j l
  by_cases e : j=↑(tap (n+1))
  · subst j
    exact b.1.symm
  apply same (k:=n+1) _ (Nat.le_trans (large t n w q r) (Nat.le_add_right _ _))
    (large t n w (!q) (advance t n w q r)) _ j (by omega)
  · have u : position t n w q r%4=t%4 := register _ _ _ _
    have v : position t n w (!q) (advance t n w q r)%4=t%4 := register _ _ _ _
    rw [span]
    omega
  intro i d
  by_cases g : i=n
  · subst i
    exact a.1.trans b.2.1.symm
  exact (a.2 i (by omega)).trans (b.2.2 i (by omega)).symm

theorem twice : advance t n w (!q) (advance t n w q r)=(!r) := by
  have f := (next t n w q r).after (span n) _ (Int.le_refl _)
  rw [←Carrier.add,←Carrier.add,Nat.add_assoc,←double] at f
  exact f.symm.trans (((clock defect (n+1)).flip _ (large t n w q r)).trans
    (congrArg Bool.not (labels t n w q r).1))

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Relay
