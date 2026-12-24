import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineTransfer

/-! The earlier comparison is the first address test.
On the other branch the physical XOR answer becomes the
second test. The same two outcomes determine both tests. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line

variable {z a : Row} {i e : Nat} (h : Seed z) (r : Ready z i a)
include h r

theorem active : Active a := by
  intro j
  exact (back h r _ (by unfold atDepth;omega)).trans (h.active j)

theorem reset : Match (advance a i) z (atDepth (22+depth z i+1)) := by
  intro j l
  have g : advance a i j=advance (advance z i) i j :=
    carried r (block i) j l
  rw [g,add,advance,recurrence]
  exact Depth.twice (record h.active h.blank i).still _ (by unfold atDepth at *;omega)

theorem cleared (j : Nat) (l : 0<j) (u : j≤depth z i) :
    advance a i (atDepth (22+j))=false :=
  (reset h r _ (by unfold atDepth;omega)).trans (h.blank _ (by unfold atDepth;omega))

theorem enabled : advance a i (-48)=true :=
  (reset h r _ (by unfold atDepth;omega)).trans h.one

theorem deeper (g : Has (advance a i) e) : depth z i<e := by
  by_cases l : depth z i<e
  · exact l
  have f := cleared h r e g.pos (by omega)
  rw [g.one] at f;contradiction

theorem firstTest :
    Has (advance a i) (depth z i+1) ↔ command a (depth z i)≠firstMask z i := by
  have f : ∀c m : Bool,(c ^^ m)=true ↔ c≠m := by decide
  rw [←f,←compare r]
  exact ⟨fun c => c.one,fun c => ⟨by omega,c,fun j l u => cleared h r j l (by omega)⟩⟩

theorem secondTest :
    Has (advance a i) (depth z i+2) ↔ command a (depth z i)=firstMask z i ∧
      written a (depth z i)≠secondMask z i (firstMask z i) := by
  have e : ∀c m : Bool,(c ^^ m)=false ↔ c=m := by decide
  have f : ∀c m : Bool,(c ^^ m)=true ↔ c≠m := by decide
  constructor
  · intro g
    have c : payload (advance a i) (depth z i)=false :=
      g.clear (depth z i+1) (by omega) (by omega)
    rw [compare r,e] at c
    have w : target (advance a i) (depth z i)=true := g.one
    rw [transfer r,c,f] at w
    exact ⟨c,w⟩
  rintro ⟨c,w⟩
  refine ⟨by omega,?_,?_⟩
  · change target (advance a i) (depth z i)=true
    rw [transfer r,c,f]
    exact w
  intro j l u
  by_cases q : j=depth z i+1
  · subst j
    change payload (advance a i) (depth z i)=false
    rw [compare r,e,c]
  exact cleared h r j l (by omega)

theorem chosen (b : Stops a) :
    let d := depth z i
    let w := advance a i
    ∃e : Nat,d<e ∧ Has w e ∧ First w (lag e) ∧ address w (lag e)=e ∧
      (e=d+1 ↔ command a d≠firstMask z i) ∧
      (e=d+2 ↔ command a d=firstMask z i ∧ written a d≠secondMask z i (firstMask z i)) := by
  obtain ⟨n,s⟩ := b
  obtain ⟨e,_,g⟩ := generated (active h r) s (long i)
  have same (j : Nat) : e=j ↔ Has (advance a i) j :=
    ⟨fun p => p ▸ g,fun q => distinct g q⟩
  exact ⟨e,deeper h r g,g,(hit g).1,(hit g).2,
    (same _).trans (firstTest h r),(same _).trans (secondTest h r)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line
