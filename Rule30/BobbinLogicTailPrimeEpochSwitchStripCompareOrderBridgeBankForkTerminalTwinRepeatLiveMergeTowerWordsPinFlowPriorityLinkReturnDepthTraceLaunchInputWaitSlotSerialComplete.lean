import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialSignal

/-! This passive serial observer recognizes exactly the
finite ceilings of the controller. An unbounded run never
raises the alarm. A bounded run raises it infinitely often. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

variable {z : Row} {d k : Nat}

theorem exactTime (h : Controller z) (f : Ends z) (v : Missing d)
    (a : Next d k) (n : Nat) (m : Mark (entry z n) d) :
    Alarm z n ↔ 2^k<n := by
  constructor
  · intro g
    obtain ⟨e,b,q⟩ := (detected h f n).mp g
    have r := distinct m q
    subst e
    exact between h m a b
  exact fun l => (signal h f n).mpr ⟨d,k,v,a,l,m⟩

theorem phase (h : Controller z) (f : Ends z) (v : Missing d)
    (a : Next d k) (g : Visit z d) :
    ∃r : Nat,r<2^k ∧ ∀n : Nat,Alarm z n ↔ 2^k<n ∧ n%2^k=r := by
  obtain ⟨r,l,q⟩ := together h a g
  refine ⟨r,l,fun n => ?_⟩
  rw [← q]
  constructor
  · intro t
    obtain ⟨e,_,u,_,_,m⟩ := (signal h f n).mp t
    have b := Nat.le_antisymm (atMost h g v ⟨n,m⟩) (atMost h ⟨n,m⟩ u g)
    subst e
    exact ⟨(exactTime h f v a n m).mp t,m⟩
  exact fun ⟨l,m⟩ => (exactTime h f v a n m).mpr l

theorem recurring (h : Controller z) (f : Ends z) {t : Nat} (b : Orbit.Blocked z t)
    (limit : Nat) : ∃n : Nat,limit<n ∧ Alarm z n := by
  obtain ⟨d,g,v⟩ := outside h b
  obtain ⟨k,a⟩ := existsNext d
  obtain ⟨r,l,q⟩ := phase h f v a g
  have p := Orbit.bound (limit+2^k+1) k
  refine ⟨r+2^k*(limit+2^k+1),by omega,(q _).mpr ⟨by omega,?_⟩⟩
  rw [Nat.add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem complete (h : Controller z) (f : Ends z) :
    (∃n : Nat,Alarm z n) ↔ ∃t : Nat,Orbit.Blocked z t := by
  constructor
  · rintro ⟨n,g⟩
    obtain ⟨d,_,v,_,_,m⟩ := (signal h f n).mp g
    exact ⟨_,blocked h ⟨n,m⟩ v⟩
  rintro ⟨_,b⟩
  obtain ⟨n,_,g⟩ := recurring h f b 0
  exact ⟨n,g⟩

theorem silence (h : Controller z) (f : Ends z) :
    (∀n : Nat,¬Alarm z n) ↔ Orbit.Deep z := by
  constructor
  · intro a
    rcases Orbit.dichotomy z with g|g
    · exact g
    obtain ⟨n,q⟩ := (complete h f).mpr g
    exact False.elim (a n q)
  intro g n q
  obtain ⟨t,b⟩ := (complete h f).mp ⟨n,q⟩
  obtain ⟨s,v⟩ := g t
  exact b s v

theorem blank : ∀n : Nat,¬Alarm seed n := by
  refine (silence Launch.original Input.finite).mpr ?_
  intro t
  exact ⟨0,(Wait.zero _ _).mpr (Nat.zero_mod _)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
