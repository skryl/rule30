import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchClock

/-! Both endpoints use finite local patterns, on a rightward
launch line and a pair of westward read lines. No trajectory
is changed or steered by the observations. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch

theorem schedule (n t : Nat) : Light (8192*n+t) ↔ Light t := by
  have h := carried ((header _).mp (every n)) t
  rw [Bridge.add] at h
  have g (i : Nat) :
      Rule30.run seed (8192*n+t) (↑(8192*n+t:Nat)-26+↑i)=
      Rule30.run seed t (↑t-26+↑i) := by
    rw [show ↑(8192*n+t:Nat)-26+↑i=↑(8192*n+t:Nat)+(-26+↑i) by omega,
      show ↑t-26+↑i=↑t+(-26+↑i) by omega,← Bridge.site,← Bridge.site]
    exact h _ (by omega)
  simp only [Light,g]

theorem detect (s : Nat) : Light s ↔ Header s := by
  constructor
  · intro h
    have e : s=8192*(s/8192)+s%8192 := by omega
    have g := h
    rw [e,schedule] at g
    have f : s%8192=0 := by
      by_cases p : s%8192=0
      · exact p
      exact False.elim ((avoid checked).2 _ (by omega : 0<s%8192) (by omega)
        ((check _).mp g))
    exact (exactly _).mpr ⟨s/8192,by omega⟩
  exact fun h i l => h i (by omega)

def Seen (s t : Nat) :=
  0<s ∧ Light s ∧ (∀u : Nat,u<t → high s u=true) ∧ high s t=false

theorem event (s t : Nat) : Seen s t ↔ Event s t := by
  rw [Seen,detect]
  exact ⟨fun ⟨l,h,g,u⟩ => ⟨l,h,g,u⟩,fun q => ⟨q.start,q.header,q.before,q.low⟩⟩

theorem follows {s : Nat} (l : 0<s) (h : Light s) :
    ∃t : Nat,Seen s t ∧ Writes s t ∧
      0<distance s t ∧ readAt s (distance s t)=true ∧
      (∀d : Nat,0<d → d<distance s t → readAt s d=false) ∧
      ∀u : Nat,Seen s u → t=u := by
  obtain ⟨t,r⟩ := finish l ((detect s).mp h)
  obtain ⟨p,f,e⟩ := nearest r
  exact ⟨t,(event _ _).mpr r,active r,p,f,e,fun _ g => unique r ((event _ _).mp g)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch
