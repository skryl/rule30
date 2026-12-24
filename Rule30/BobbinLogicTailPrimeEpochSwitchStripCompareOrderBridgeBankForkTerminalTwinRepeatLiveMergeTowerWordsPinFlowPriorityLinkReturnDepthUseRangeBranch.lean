import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthUseRangeSite

/-! All first writes, comparison values and old second
targets occur on every visit across the same eight rows.
They can be arbitrarily far into the generating region. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range

def choose (d : Nat) (v : Bool) := flip (value d == v) (lag d)

theorem selected (d : Nat) (v : Bool) : read d (choose d v)=v := by
  unfold read choose flip
  cases value d <;> cases v <;> cases decide (lag d%2=1) <;> decide

theorem target (d : Nat) (v x : Bool) :
    ((x ^^ choose d v) ^^ choose d v)=x := by
  cases x <;> cases choose d v <;> decide

def Branch (z : Row) (p n d : Nat) (v x y : Bool) :=
  let t := date p n d
  let j := center p n d
  let r := Rule30.run z
  r (t+1) (j-2)=y ∧ r (t+1) (j-1)=x ∧ r (t+1) j=v ∧
    r (t+2) (j-1)=(if v then !y else y ^^ x)

theorem decision {z : Row} {p n d : Nat} {v x y : Bool}
    (a : Actions z p n d (choose d v) (x ^^ choose d v) y) :
    Branch z p n d v x y := by
  obtain ⟨_,_,_,g,f,h,s⟩ := a
  rw [target] at f
  rw [selected] at h
  rw [operation,target,selected] at s
  refine ⟨g,f,h,s.trans ?_⟩
  cases v <;> cases x <;> cases y <;> decide

theorem branches {a b : Bool} {z : Row} {p d : Nat}
    (r : Record (program a b) p d) (h : Admits a b d z)
    (n : Nat) (v x y : Bool) :
    ∃w : Row,RangeOf z w d 3 ∧ Branch w p n d v x y := by
  obtain ⟨w,g,f,_⟩ := complete z p n d (choose d v) (x ^^ choose d v) y
  exact ⟨w,g,decision (sameSite (pulse r (allowed h g) n) f)⟩

theorem unbounded (a b : Bool) (limit : Nat) :
    let z := program a b
    ∃p d : Nat,0<p ∧ limit<d ∧ Record z p d ∧
      (∀n : Nat,
        let w := epoch z p (2*n+1)
        Actions z p n d (w (atDepth (d+1))) (w (atDepth (d+2))) (cell w (lag d+1) (d+3))) ∧
      (∀n : Nat,∀v x y : Bool,∃w : Row,RangeOf z w d 3 ∧ Branch w p n d v x y) := by
  obtain ⟨d,l,_,r⟩ := existsRecord a b limit
  have h : Admits a b d (program a b) := fun _ _ => rfl
  exact ⟨period limit,d,positive _,l,r,actual r h,branches r h⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Range
