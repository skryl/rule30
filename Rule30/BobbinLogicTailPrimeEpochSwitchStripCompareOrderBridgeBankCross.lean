import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankProjection
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailFirst

/-! Fixed receiving rank and independent earlier operand. All the
other loaded bits stay available. No time offset between different
input rows is needed for a physical transmission. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
open Carrier (ray)
open Trio (bit)

def set (w : Nat → Bool) (i : Nat) (b : Bool) (k : Nat) :=
  if k=i then b else w k

def signal (t i j : Nat) (w : Nat → Bool) (b : Bool) (u : Nat) :=
  Carrier.sample seed (phase t j (set w i b)+u) (↑(tap j)-2)

def input (x : Row) (t i j : Nat) (w : Nat → Bool) (b r : Bool) :=
  installed x t j (set w i b) r

variable {x : Row} {t i j u : Nat} {w : Nat → Bool} {b r : Bool}

theorem operand (a : input x t i j w b r) (l : i<j) (u : Nat) :
    bit x (tap i) (t+u)=(b ^^ Projection.correction t i w u) := by
  have f : ∀k : Nat,k<i → set w i b k=w k := fun k e => if_neg (by omega)
  have z := Projection.lower a l u
  rw [Projection.depends f,show set w i b i=b by exact if_pos rfl] at z
  exact z

theorem control (a : input x t i j w b r) (u : Nat) :
    source x (t+u) (tap j)=signal t i j w b u := by
  rw [signal,Carrier.sample_eq]
  exact follows a u _ (by omega)

theorem separates (l : i<j) (t : Nat) (w : Nat → Bool) (s : Nat) :
    ∃u : Nat,s≤u ∧ u<s+tap j ∧ signal t i j w false u≠signal t i j w true u := by
  obtain ⟨x,hx⟩ := Shield.possible t j (set w i false) false
  obtain ⟨y,hy⟩ := Shield.possible t j (set w i true) false
  have e : tap i<tap j := taller defect l
  apply Classical.byContradiction
  intro bad
  have f : samePair x y (t+s) (t+s) (↑(tap j)-2) (tap j) := by
    intro u b
    have g : source x (t+(s+u)) (tap j)=source y (t+(s+u)) (tap j) := by
      rw [control hx,control hy]
      exact Classical.byContradiction (fun e => bad ⟨s+u,by omega,by omega,e⟩)
    rw [Nat.add_assoc,show (↑(tap j):Int)-2+1=↑(tap j)-1 by omega,below hx,below hy]
    exact ⟨g,rfl⟩
  have z : bit x (tap i) (t+s)=bit y (tap i) (t+s) :=
    f.recover (by omega) _ (by omega) (by omega)
  rw [operand hx l s,operand hy l s] at z
  exact (show ∀b : Bool,(false ^^ b)≠(true ^^ b) by decide) _ z

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Cross
