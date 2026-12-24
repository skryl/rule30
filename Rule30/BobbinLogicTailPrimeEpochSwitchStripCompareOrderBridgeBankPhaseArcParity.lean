import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcSeries

/-! Compare four rows spaced p ticks apart. Seek a launch at which
the sender XORs both bits of the phase index, and the later signal
is a nonlinear function of these same two bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair)
open Trio (bit)

def block (p : Nat) := p+p+(p+p)

def parity (x : Row) (j p t : Nat) :=
  (source x t j ^^ source x (t+p) j) ^^
    (source x (t+(p+p)) j ^^ source x (t+(p+p)+p) j)

def cross (x : Row) (i j p d u : Nat) :=
  gap x i p u=true ∧ parity x j p (u+d)=true

def signature (x : Row) (j p t : Nat) :=
  (bit x j t ^^ bit x j (t+p)) ^^ (bit x j (t+(p+p)) ^^ bit x j (t+(p+p)+p))

variable {x : Row} {i j p d u s h : Nat}

theorem advances (a : Pair x s i j (p+p) h) (l : s≤u) :
    signature x j p (u+1)=(signature x j p u ^^ parity x j p u) := by
  simp only [signature,bit,parity]
  rw [show u+1+p=u+p+1 by omega,show u+1+(p+p)=u+(p+p)+1 by omega,
    show u+(p+p)+1+p=u+(p+p)+p+1 by omega,(a.right _ l).write,
    (a.right (u+p) (by omega)).write,(a.right (u+(p+p)) (by omega)).write,
    (a.right (u+(p+p)+p) (by omega)).write]
  simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem unchangedGap (a : Pair x s i j (p+p) h) (l : s≤u) :
    gap x i p (u+block p)=gap x i p u := by
  rw [block,←Nat.add_assoc,cycle a (by omega),cycle a l]

theorem bridge (a : Pair x s i j (p+p) h) (l : s≤u)
    (e : ¬cross x i j p d u) (f : ¬cross x i j p d (u+p)) :
    parity x j p (u+d)=(lane x i j p d u ^^ lane x i j p d (u+block p)) := by
  rw [lane,lane,unchangedGap a l]
  cases z : gap x i p u with
  | true =>
    exact (show ∀b : Bool,b≠true → b=false by decide) _ (fun v => e ⟨z,v⟩)
  | false =>
    have g : gap x i p (u+p)=true := by rw [opposite a l,z];rfl
    have y : parity x j p (u+p+d)=false :=
      (show ∀b : Bool,b≠true → b=false by decide) _ (fun v => f ⟨g,v⟩)
    rw [parity,show u+p+d=u+d+p by omega,
      show u+d+p+p=u+d+(p+p) by omega,show u+d+p+(p+p)=u+d+(p+p)+p by omega,
      show u+d+(p+p)+p+p=u+block p+d by unfold block;omega] at y
    rw [parity]
    exact (show ∀a b c d e : Bool,(b ^^ c ^^ (d ^^ e))=false →
      (a ^^ b ^^ (c ^^ d))=(a ^^ e) by decide) _ _ _ _ _ y

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
