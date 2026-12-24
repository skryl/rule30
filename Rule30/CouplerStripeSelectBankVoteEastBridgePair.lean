import Rule30.CouplerStripeSelectBankVoteEastBridgeCompare

/-! Both operands of the last pair are physically delivered
before the launch. The first differing member can be either the
eastern or the western one. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

def pair (p q : Point) := 2*(q.slot-p.slot-1)

def enabled (x y : Row) (j : Nat) (p : Point) (i : Nat) :=
  (output x j p i ^^ output y j p i) || (output x j p (i+1) ^^ output y j p (i+1))

def localOr (x : Row) (t : Nat) (p : Point) (i : Nat) :=
  right x t (place p i) || right x t (place p (i+1))

variable {x y : Row} {j n i t : Nat} {p q : Point}

theorem lastPair (a : Hit x j p q n) : pair p q≤n ∧ n≤pair p q+1 := by
  have := a.reached
  have := atMarker q
  have := level p n
  unfold pair
  omega

theorem aligned (a : Hit x j p q n) : place p (pair p q)-2=Depth.slot q.slot := by
  have := advance a
  rw [level]
  unfold pair Depth.slot
  omega

theorem both (a : Hit x j p q n) (l : i≤pair p q) :
    date x j p i<date x j p (i+1) ∧ date x j p (i+1)<q.tick := by
  have v := lastPair a
  exact ⟨Flow.increasing ..,Nat.lt_of_le_of_lt (monotone x j p (by omega)) a.prior⟩

theorem pairEquality (s : Shared (place p i+1) x y) (j t : Nat) :
    (output x j p i=output y j p i ∧ output x j p (i+1)=output y j p (i+1)) ↔
    (right x t (place p i)=right y t (place p i) ∧
      right x t (place p (i+1))=right y t (place p (i+1))) := by
  rw [sameOutput s j t]
  have v (e : right x t (place p i)=right y t (place p i)) :
      Shared (place p (i+1)+1) x y := by
    rw [show place p (i+1)=place p i-1 from Flow.nextSite _ _]
    exact Rise.wider s e
  exact ⟨fun z => ⟨z.1,(sameOutput (v z.1) j t).mp z.2⟩,
    fun z => ⟨z.1,(sameOutput (v z.1) j t).mpr z.2⟩⟩

theorem signed (s : Shared (place p i+1) x y)
    (u : right y t (place p i)=false) (v : right y t (place p (i+1))=false) (j : Nat) :
    localOr x t p i=enabled x y j p i := by
  have z := pairEquality s j t
  rw [u,v] at z
  exact (show ∀a b c d e f : Bool,
    ((a=b ∧ c=d) ↔ (e=false ∧ f=false)) → (e || f)=((a ^^ b) || (c ^^ d)) by decide)
      _ _ _ _ _ _ z

theorem nextBit (x : Row) (t : Nat) (p : Point) (i : Nat) :
    right x (t+1) (place p i-2)=(right x t (place p i-2) ^^ localOr x t p i) := by
  rw [Switch.Register.advance,localOr,
    show place p i-2+1=place p (i+1) by rw [level,level];omega,Int.sub_add_cancel,Bool.or_comm]

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
