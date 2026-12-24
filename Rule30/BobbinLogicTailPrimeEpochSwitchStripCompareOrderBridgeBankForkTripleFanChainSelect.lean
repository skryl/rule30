import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainFresh

/-! Nonlinear selection of the sender's newest output. The two
phase choices of the following rank provide either old target
without altering the first operation or its stored answer. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

def selected (n v w : Nat) := pulse (n+1) v w ^^ pulse (n+1) v (w+count n)

def bias (n b v w : Nat) := pulse (n+1) v w ^^ (selected n v w && state n (b+1) w)

theorem interaction (n v : Nat) :
    total (selected n v) (count n)=demand (n+1) v := by
  change total (fun i => pulse (n+1) v i ^^ pulse (n+1) v (i+count n)) _=_
  rw [demand,double,split,add]

theorem witness (n v : Nat) (o : demand (n+1) v=true) :
    ∃w : Nat,w<count n ∧ selected n v w=true := someTrue ((interaction n v).trans o)

theorem decision (n b v w : Nat) (l : ready n≤b) (g : ready (n+1)≤v)
    (c e : Bool) (h : Nat) :
    pulse (n+1) v (word n w c e h)=
      (bias n b v w ^^ (selected n v w && state n (b+1) (word n w c e h))) := by
  rw [(following _ _ _ _ _ _ g).2,(key n (b+1) w c e h (by omega)).1,bias,selected]
  cases c
  · rw [Bool.xor_false,Bool.xor_assoc,Bool.xor_self,Bool.xor_false];rfl
  exact (show ∀a b x : Bool,b=(a ^^ ((a ^^ b) && x) ^^ ((a ^^ b) && (x ^^ true)))
    by decide) _ _ _

theorem update (n b v w : Nat) (l : ready n≤b) (g : ready (n+1)≤v)
    (c e : Bool) (h : Nat) :
    let z := word n w c e h
    state n (b+1) z=(state n b z ^^ pulse n b w) ∧
    state (n+1) (v+1) z=(state (n+1) v z ^^
      (bias n b v w ^^ (selected n v w && state n (b+1) z))) := by
  dsimp only
  constructor
  · rw [write _ _ _ l,(key n b w c e h l).2]
  rw [write _ _ _ g,decision n b v w l g c e h]

theorem casesAt (n b v w : Nat) (l : ready n≤b) (g : ready (n+1)≤v) (x y : Bool) :
    ∃c e : Bool,∀h : Nat,
      let z := word n w c e h
      state n (b+1) z=x ∧ state (n+1) v z=y ∧
      state (n+1) (v+1) z=(y ^^ (bias n b v w ^^ (selected n v w && x))) := by
  let c := state n (b+1) w ^^ x
  let e := state (n+1) v (place n w c) ^^ y
  refine ⟨c,e,?_⟩
  intro h
  have a : state n (b+1) (word n w c e h)=x := by
    rw [(key n (b+1) w c e h (by omega)).1]
    unfold c
    rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have d : state (n+1) v (word n w c e h)=y := by
    rw [(following _ _ _ _ _ _ g).1]
    unfold e
    rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  refine ⟨a,d,?_⟩
  rw [(update n b v w l g c e h).2,a,d]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
