import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcCross

/-! Turn the four phase comparisons into four different physical
initial rows. The two data bits XOR at launch and jointly control
a later Toffoli update on one common schedule. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair)
open Trio (bit test)

def delay (p : Nat) : Bool → Bool → Nat
  | false,false => 0
  | true,false => p
  | false,true => p+p
  | true,true => p+p+p

def rows (x : Row) (p : Nat) (a b : Bool) := ray x (delay p a b)

theorem atTime (x : Row) (p : Nat) (a b : Bool) (t : Nat) :
    ray (rows x p a b) t=ray x (t+delay p a b) := by
  rw [rows,←Carrier.add,Nat.add_comm]

variable {x : Row} {i j p d u s h : Nat}

theorem shiftedPair (g : Pair x s i j (p+p) h) (a b : Bool) :
    Pair (rows x p a b) s i j (p+p) h := by
  have f {t k m : Nat} (r : Active x (t+delay p a b) k m) :
      Active (rows x p a b) t k m := by
    obtain ⟨v,w,c⟩ := r
    refine ⟨?_,?_,?_⟩
    · rw [atTime];exact v
    · rw [atTime,atTime,show t+m+delay p a b=t+delay p a b+m by omega];exact w
    rw [atTime,atTime,show t+m+delay p a b=t+delay p a b+m by omega];exact c
  exact ⟨g.order,g.small,g.large,g.ratio,fun t l => f (g.left _ (by omega)),
    fun t l => f (g.right _ (by omega))⟩

theorem launchBit (g : Pair x s i j (p+p) h) (l : s≤u) (e : cross x i j p d u)
    (a b : Bool) : bit (rows x p a b) i u=(bit x i u ^^ (a ^^ b)) := by
  have w := (g.left u l).flip
  have y := (g.left (u+p) (by omega)).flip
  have z := e.1
  rw [gap,bit,bit] at z
  rw [bit,atTime,bit]
  cases a <;> cases b <;> simp only [delay,Nat.add_zero,Bool.false_xor,Bool.xor_false,
    Bool.true_xor,Bool.xor_true,Bool.not_true]
  · rw [w,Bool.not_false,Bool.xor_true]
  · exact (show ∀a b : Bool,(a ^^ b)=true → b=(!a) by decide) _ _ z
  rw [show u+(p+p+p)=u+p+(p+p) by omega,y]
  exact (show ∀a b : Bool,(a ^^ b)=true → (!b)=a by decide) _ _ z

private theorem oddTable : ∀b c d e : Bool,((b ^^ c) ^^ (d ^^ e))=true →
    ∃f g w : Bool,b=test f g w false false ∧ c=test f g w true false ∧
      d=test f g w false true ∧ e=test f g w true true := by decide +kernel

theorem truth (e : cross x i j p d u) :
    ∃f g w : Bool,∀a b : Bool,
      source (rows x p a b) (u+d) j=test f g w a b := by
  obtain ⟨f,g,w,v,z,y,c⟩ := oddTable _ _ _ _ e.2
  refine ⟨f,g,w,?_⟩
  intro a b
  rw [source,atTime]
  cases a <;> cases b <;> simp only [delay,Nat.add_zero]
  · exact v
  · exact y
  · exact z
  rw [show u+d+(p+p+p)=u+d+(p+p)+p by omega]
  exact c

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
