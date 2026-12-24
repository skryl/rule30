import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchSelect

/-! The generated marker triggers a comparison and two
consecutive writes at a single physical site. All indices
below are determined by the launch and first falling pair. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch

def Writes (s t : Nat) :=
  let d := distance s t
  let j := target s t
  let u := readAt s (d+1)
  let x := readAt s (d+2)
  let r := Rule30.run seed
  r (s+t) (j-2)=flip x t ∧ r (s+t) (j-1)=flip u t ∧ r (s+t) j=false ∧
  r (s+t+1) (j-1)=(x ^^ u) ∧ r (s+t+1) j=Use.Range.read d u ∧
  r (s+t+2) (j-1)=Use.Range.operation d u x (r (s+t+1) (j-2))

theorem active {s t : Nat} (h : Event s t) : Writes s t := by
  obtain ⟨k,n,rfl,rfl⟩ := (classify _ _).mp h
  have r := (rank false false k).2.2
  have z : Use.Range.Admits false false (depth false false k) seed := fun _ _ => rfl
  have g := Use.Range.actual r z n
  dsimp only [Use.Range.Actions] at g
  obtain ⟨a,b,c,d,e,f,q⟩ := g
  rw [← d] at q
  unfold Writes
  dsimp only
  rw [(selected k n).2,target,(selected k n).1,readAt,readAt,
    ← Bridge.site,← Bridge.site]
  exact ⟨a,b,c,e,f,q⟩

theorem triggered {s t : Nat} (h : Event s t) :
    let j := target s t
    let r := Rule30.run seed
    let gate := r (s+t+1) j
    let x := r (s+t+1) (j-1)
    let y := r (s+t+1) (j-2)
    r (s+t+2) (j-1)=(if gate then !y else y ^^ x) := by
  obtain ⟨_,_,_,x,g,u⟩ := active h
  dsimp only
  rw [u,x,g,Use.Range.operation]
  have f : ∀a b c : Bool,(c ^^ (a || b))=(if b then !c else c ^^ a) := by decide
  exact f _ _ _

theorem unlimited (limit : Nat) :
    ∃s t : Nat,limit<s ∧ limit<t ∧ Event s t ∧ Writes s t := by
  obtain ⟨s,t,l,g,h⟩ := late limit
  exact ⟨s,t,l,g,h,active h⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
