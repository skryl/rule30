import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitBound

/-! One occurrence on blank input yields a common finite
search bound for the same read test on all inputs, including
those whose waits do not grow without bound. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit

def limit (n t w : Nat) := max (modulus t+n) (2^(2*t+w))

variable {z : Row} {n t w : Nat} {P : Row → Prop}

theorem uniform (h : Controller z) (f : ReadTest P w)
    (g : ∀y : Row,Prefix y (entry seed n) (2*t) → P y) :
    Occurs z P ↔ Within z P (limit n t w) := by
  refine ⟨?_,fun ⟨i,_,a⟩ => ⟨i,a⟩⟩
  intro a
  rcases casesAt h t with b|⟨r,l,q⟩
  · obtain ⟨i,u,v⟩ := (search h b f).mp a
    exact ⟨i,by unfold limit;omega,v⟩
  have b := (q r).mpr (Nat.mod_eq_of_lt l)
  exact ⟨r+n,by unfold limit;omega,g _ (after h b n)⟩

theorem witness (f : ReadTest P w) (g : Occurs seed P) :
    ∃m : Nat,∀z : Row,Controller z → (Occurs z P ↔ Within z P m) := by
  obtain ⟨i,p⟩ := g
  obtain ⟨d,_,q⟩ := f _ p
  refine ⟨limit i (lag (d+w)) w,fun z h => uniform h f ?_⟩
  exact fun y l => q y (reduce l (by unfold lag;omega))

theorem restricted (h : Controller z) (f : ReadTest P w)
    (g : ¬Occurs seed P) (q : Occurs z P) :
    ∃t : Nat,Blocked z t ∧ Within z P (2^(2*t+w)) := by
  rcases dichotomy z with d|⟨t,b⟩
  · exact False.elim (g ((language h d (localTest f)).mp q))
  exact ⟨t,b,(search h b f).mp q⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit
