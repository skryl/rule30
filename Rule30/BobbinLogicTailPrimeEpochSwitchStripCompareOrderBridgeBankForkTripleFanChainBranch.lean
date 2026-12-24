import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainProgram

/-! At every link the same old receiver bit is reachable on
both branches while varying only one binary digit. When the
receiver is initially zero, both latches start clear and the
two operations leave different physical results. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

theorem vary (n r : Nat) (e : Bool) (h : Nat) :
    word n r true e h=word n r false e h+count n := by
  cases e <;> simp only [word,place,Bool.false_eq_true,if_false,if_true] <;> omega

theorem different (n r t : Nat) (e : Bool) (h : Nat) (l : ready n≤t) :
    state n t (word n r true e h)=(!state n t (word n r false e h)) := by
  rw [vary,flip _ _ _ l]

theorem prior (n r : Nat) (e : Bool) (h : Nat) :
    instruction n (word (n+1) r true e h)=(!instruction n (word (n+1) r false e h)) := by
  rw [vary,change]

theorem history (n r i : Nat) (e : Bool) (h : Nat) (l : i+1<n) :
    let w := word n r false e h
    let z := word n r true e h
    instruction i z=instruction i w ∧ old i z=old i w ∧ new i z=new i w := by
  dsimp only
  rw [vary]
  exact preserved _ _ _ l

theorem reset (n w : Nat) (g : state (n+1) (arrive n) w=false) :
    old n w=false ∧ new n w=instruction n w := by
  have l := settled n
  unfold stable at l
  have h : old n w=false := by
    rw [old,latch _ _ _ (by omega),g]
    rfl
  rw [(execute _ _).1,h]
  exact ⟨rfl,(show ∀m : Bool,applyMode m false=m by decide) _⟩

theorem raw (n r : Nat) (a : clean n (arrive n) r=true) (c e : Bool) (h : Nat) :
    let z := word n r c e h
    state (n+1) (arrive n) z=(state (n+1) (arrive n) r ^^ e) ∧
    pulse (n+1) (arrive n) z=(pulse (n+1) (arrive n) r ^^ c) := by
  dsimp only
  rw [clean,Bool.and_eq_true,selected,gap] at a
  rw [(following n _ _ c e h (threshold n)).1,(following n _ _ c e h (threshold n)).2]
  cases c
  · simp [place]
  have g := (show ∀x y p q : Bool,((p ^^ q)=true ∧ (!(x ^^ y))=true) →
    y=x ∧ q=(p ^^ true) by decide) _ _ _ _ a
  simp only [place,if_true,g.1,g.2,and_self]

theorem chooseOld (n r : Nat) (a : clean n (arrive n) r=true) (y : Bool) :
    ∃e : Bool,∀c : Bool,∀h : Nat,
      let z := word n r c e h
      state (n+1) (arrive n) z=y ∧
      instruction n z=(y ^^ (pulse (n+1) (arrive n) r ^^ c)) := by
  let e := state (n+1) (arrive n) r ^^ y
  refine ⟨e,?_⟩
  intro c h
  dsimp only
  rw [instruction,write _ _ _ (threshold n),(raw n r a c e h).1,(raw n r a c e h).2]
  unfold e
  rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  exact ⟨rfl,rfl⟩

theorem branches (n : Nat) :
    ∃r : Nat,r<count n ∧ clean n (arrive n) r=true ∧ ∃e : Bool,∀c : Bool,∀h : Nat,
      let z := word n r c e h
      state (n+1) (arrive n) z=false ∧
      instruction n z=(pulse (n+1) (arrive n) r ^^ c) ∧
      old n z=false ∧ new n z=(pulse (n+1) (arrive n) r ^^ c) := by
  obtain ⟨r,l,a⟩ := (common n).concrete
  obtain ⟨e,g⟩ := chooseOld _ _ a false
  refine ⟨r,l,a,e,?_⟩
  intro c h
  obtain ⟨x,y⟩ := g c h
  rw [Bool.false_xor] at y
  obtain ⟨u,v⟩ := reset _ _ x
  exact ⟨x,y,u,v.trans y⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
