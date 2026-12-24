import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPoint

/-! A still-busy read dominates every launch skipped during
that time. Consequently the stored point records the maximum
depth over *all* positive launches through this one. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial

structure Top (z : Row) (n d : Nat) : Prop where
  found : ∃s : Nat,0<s ∧ s≤n ∧ Mark (entry z s) d
  largest : ∀s e : Nat,0<s → s≤n → Mark (entry z s) e → e≤d

inductive Track (z : Row) : Nat → Int → Prop
  | start {t : Nat} (g : Seen (entry z 1) t) :
      Track z 1 (spot (entry z 1) t-↑t)
  | next {s n t : Nat} {r : Int} (p : Track z s r) (a : Resume z s n)
      (g : Seen (entry z n) t) : Track z n (hold (entry z n) t r)

def Alarm (z : Row) (n : Nat) :=
  ∃s r t,Track z s r ∧ Resume z s n ∧ Seen (entry z n) t ∧
    equal (entry z n) t r=true

variable {z : Row} {s n d e t : Nat} {r : Int}

theorem marked (h : Controller z) (f : Ends z) (l : 0<s) (g : Seen (entry z s) t) :
    0<t ∧ Mark (entry z s) (address (entry z s) t) := by
  obtain ⟨i,m⟩ := existsMark f l
  obtain ⟨a,b⟩ := locate (returnAt h s) m
  rw [Input.unique g a,b]
  exact ⟨by have q := m.pos;unfold lag;omega,m⟩

theorem extend (h : Controller z) (f : Ends z) (q : Top z s d)
    (l : s≤n) (b : ¬Free z s n) : Top z n d := by
  obtain ⟨i,u,v,m⟩ := q.found
  obtain ⟨e,g⟩ := existsMark f (by omega : 0<s)
  have w := q.largest s e (by omega) (Nat.le_refl _) g
  refine ⟨⟨i,u,by omega,m⟩,?_⟩
  intro j k a c p
  by_cases x : j≤s
  · exact q.largest j k a x p
  have y : ¬Free z s j := by
    rintro ⟨t,r,d⟩
    exact b ⟨t,r,by omega⟩
  obtain ⟨o,m,r⟩ := skipped h g (by omega) y
  have e := distinct p r
  omega

theorem combine (q : Top z (n-1) d) (l : 0<n) (a : Mark (entry z n) e) :
    Top z n (max d e) := by
  obtain ⟨i,u,v,m⟩ := q.found
  constructor
  · by_cases g : d≤e
    · rw [Nat.max_eq_right g]
      exact ⟨n,l,Nat.le_refl _,a⟩
    rw [Nat.max_eq_left (by omega)]
    exact ⟨i,u,by omega,m⟩
  intro j k b c p
  by_cases r : j=n
  · subst j
    have f := distinct p a
    omega
  have f := q.largest j k b (by omega) p
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial
