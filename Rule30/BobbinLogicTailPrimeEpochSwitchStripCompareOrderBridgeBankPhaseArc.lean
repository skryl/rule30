import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseTower

/-! Compare phases p ticks apart when the sender has half-period
2p. At least once per target half-period the sender difference
must propagate with a prescribed delay to the target control. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair)
open Trio (bit)

def signal (x : Row) (i j p d u : Nat) :=
  gap x i p u=true ∧ source x (u+d) j≠source x (u+d+p) j

def lane (x : Row) (i j p d u : Nat) :=
  (!gap x i p u) && source x (u+d) j

def total (x : Row) (i j p d u : Nat) : Nat → Bool
  | 0 => false
  | m+1 => total x i j p d u m ^^ lane x i j p d (u+m)

variable {x : Row} {i j p d u s h : Nat}

theorem opposite (a : Pair x s i j (p+p) h) (l : s≤u) :
    gap x i p (u+p)=(!gap x i p u) := by
  rw [gap,gap,bit,bit,bit,bit,Nat.add_assoc,(a.left u l).flip]
  exact (show ∀a b : Bool,(b ^^ (!a))=(!(a ^^ b)) by decide) _ _

theorem cycle (a : Pair x s i j (p+p) h) (l : s≤u) :
    gap x i p (u+(p+p))=gap x i p u := by
  rw [←Nat.add_assoc,opposite a (by omega),opposite a l,Bool.not_not]

theorem cancel (a : Pair x s i j (p+p) h) (l : s≤u)
    (e : ¬signal x i j p d u) (f : ¬signal x i j p d (u+p)) :
    (source x (u+d) j ^^ source x (u+d+p) j)=
    (lane x i j p d u ^^ lane x i j p d (u+(p+p))) := by
  rw [lane,lane,cycle a l]
  cases b : gap x i p u with
  | true =>
    have v : source x (u+d) j=source x (u+d+p) j :=
      Classical.byContradiction (fun z => e ⟨b,z⟩)
    rw [v,Bool.xor_self]
    rfl
  | false =>
    have k : gap x i p (u+p)=true := by rw [opposite a l,b];rfl
    have v : source x (u+p+d) j=source x (u+p+d+p) j :=
      Classical.byContradiction (fun z => f ⟨k,z⟩)
    rw [show u+p+d=u+d+p by omega] at v
    rw [v,show u+(p+p)+d=u+d+p+p by omega]
    rfl

theorem sum (a : Pair x s i j (p+p) h) (l : s≤u)
    (e : ∀v : Nat,u≤v → v<u+(p+p) → ¬signal x i j p d v)
    (m : Nat) (b : m≤p) :
    gap x j p (u+d+m)=(gap x j p (u+d) ^^
      (total x i j p d u m ^^ total x i j p d (u+(p+p)) m)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have c := cancel a (show s≤u+m by omega) (e _ (by omega) (by omega))
      (e _ (by omega) (by omega))
    have step : gap x j p (u+d+m+1)=(gap x j p (u+d+m) ^^
        (source x (u+m+d) j ^^ source x (u+m+d+p) j)) := by
      rw [gap,gap,bit,bit,show u+d+m+1+p=u+d+m+p+1 by omega,
        (a.right (u+d+m) (by omega)).write,(a.right (u+d+m+p) (by omega)).write,
        show u+m+d=u+d+m by omega]
      exact (show ∀a b c d : Bool,(a ^^ b ^^ (c ^^ d))=(a ^^ c ^^ (b ^^ d)) by decide) _ _ _ _
    rw [←Nat.add_assoc,step,c,ih (by omega),total,total,
      show u+m+(p+p)=u+(p+p)+m by omega]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
