import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainBranch

/-! A common XOR mask on the physical characteristic between the
two registers. With odd separation the characteristic ends at
the adjacent equal copy of the write pulse. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
open Carrier (ray)

theorem pair (n w : Nat) : Rail.Pair (deck w) (ready (n+1))
    (site n) (site (n+1)) (width n) (width (n+1)) :=
  ⟨growing n,positive _,positive _,by rw [twice];exact Nat.dvd_refl _,
    fun t g => active n t w (Nat.le_trans (earlier n) g),fun t g => active (n+1) t w g⟩

theorem distance (n : Nat) : Phase.Arc.normal (site n) (site (n+1)) (lag n) := by
  have g := Phase.Arc.spare (pair n 0)
  unfold Phase.Arc.normal lag Phase.Arc.distance
  omega

theorem late (n : Nat) : ready (n+1)≤leaveAt n := by
  have h := (valid (common n)).2.1
  unfold stable start at h
  omega

theorem flight (n w : Nat) : Phase.Arc.Action (deck w) (site n) (site (n+1))
    (leaveAt n) (lag n) (width (n+1)) (state n (leaveAt n) w) (pulse (n+1) (arrive n) w) :=
  Phase.Arc.actionAt (pair n w) (late n) (distance n) rfl rfl

def pathMask (n w : Nat) := Rail.mask (ray (deck w) (leaveAt n)) (site n) (lag n)

theorem route (n w : Nat) : pathMask n w=(state n (leaveAt n) w ^^ pulse (n+1) (arrive n) w) :=
  (flight n w).mask

theorem shared (n r : Nat) (a : clean n (arrive n) r=true) (c e : Bool) (h : Nat) :
    pathMask n (word n r c e h)=pathMask n r := by
  rw [route,route,(raw _ _ a c e h).2,
    (key _ _ _ _ _ _ (Nat.le_trans (earlier n) (late n))).1]
  exact (show ∀x y z : Bool,(x ^^ z ^^ (y ^^ z))=(x ^^ y) by decide) _ _ _

theorem carried (n r b : Nat) (l : ready n≤b)
    (a : clean n (arrive n) r=true) (c e : Bool) (h : Nat) :
    let z := word n r c e h
    pulse (n+1) (arrive n) z=
      (state n (b+1) z ^^ correction n (b+1) (leaveAt n) r ^^ pathMask n r) := by
  dsimp only
  rw [←stored _ _ _ _ _ _ _ (by omega) (Nat.le_trans (earlier n) (late n)),
    ←shared n r a c e h,route,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
