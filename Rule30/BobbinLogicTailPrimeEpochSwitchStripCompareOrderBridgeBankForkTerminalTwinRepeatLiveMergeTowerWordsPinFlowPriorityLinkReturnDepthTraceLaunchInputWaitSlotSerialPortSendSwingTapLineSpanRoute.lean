import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSignal

/-! The same earlier bit selects the next address test.
A low candidate on a finite input means that a strictly
deeper read takes place. Such reads are unbounded on the seed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span

variable {z a : Row} {i k j e : Nat} (h : Seed z)
include h

theorem clear (f : In z j a) (n : Nat) (l : 0<e) (u : e<depth z j) :
    receive a j n (atDepth (22+e))=false :=
  (repeated h f (n+1) _ (by unfold atDepth;omega)).trans
    (h.blank _ (by unfold atDepth;omega))

theorem starts (f : In z j a) (n : Nat) (g : Has (receive a j n) e) :
    depth z j≤e ∧ (e=depth z j ↔ bit (receive a j n) (depth z j)=true) := by
  have v := (bound h.active h.blank j).2.pos
  have p : depth z j≤e := by
    by_cases q : depth z j≤e
    · exact q
    have c := clear h f n g.pos (by omega)
    rw [g.one] at c;contradiction
  refine ⟨p,⟨fun q => by rw [←q];exact g.one,?_⟩⟩
  intro b
  by_cases r : e=depth z j
  · exact r
  have q := g.clear (depth z j) v (by omega)
  rw [bit,q] at b;contradiction

theorem chooses (f : In z (stage i k) a) (s : Stops a) (n : Nat) :
    let j := stage i k
    let b := receive a j n
    ∃d : Nat,depth z j≤d ∧ Has b d ∧ First b (lag d) ∧ address b (lag d)=d ∧
      (d=depth z j ↔ signal z a i k n≠polarity z i k) := by
  obtain ⟨m,b⟩ := s
  have g : Active a := fun t => (f _ (by unfold atDepth;omega)).trans (h.active t)
  have l : 2≤block (stage i k)*(n+1) := by
    rw [Nat.mul_succ];have q := long (stage i k);omega
  obtain ⟨d,_,p⟩ := Tap.generated g b l
  obtain ⟨v,c⟩ := starts h f n p
  rw [transmit h f n,show ∀x y : Bool,(x ^^ y)=true ↔ x≠y by decide] at c
  exact ⟨d,v,p,(hit p).1,(hit p).2,c⟩

theorem deep (i k s n : Nat) :
    let j := stage i k
    let u := 2^(s+1)*(2*n+1)-1
    depth z j+s<depth z (stage j s) ∧
      Has (receive z j u) (depth z (stage j s)) ∧
      signal z z i k u=polarity z i k := by
  let j := stage i k
  let u := 2^(s+1)*(2*n+1)-1
  have p : 0<2^(s+1)*(2*n+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have q : receive z j u=sample z (stage j s) n := by
    rw [receive,epochAt,Depth.epoch,Depth.epoch,show u+1=2^(s+1)*(2*n+1) by
      unfold u;omega,stage,show j+s+1=j+(s+1) by omega,size,Nat.mul_assoc]
  have g : Has (receive z j u) (depth z (stage j s)) := by
    rw [q];exact visit h.active h.blank _ _
  have f : In z (stage i k) z := fun _ _ => rfl
  have l := farther h j s
  have b : bit (receive z j u) (depth z j)=false :=
    g.clear _ (bound h.active h.blank j).2.pos (by omega)
  have w := (transmit h f u).symm.trans b
  exact ⟨l,g,(show ∀x y : Bool,(x ^^ y)=false → x=y by decide) _ _ w⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span
