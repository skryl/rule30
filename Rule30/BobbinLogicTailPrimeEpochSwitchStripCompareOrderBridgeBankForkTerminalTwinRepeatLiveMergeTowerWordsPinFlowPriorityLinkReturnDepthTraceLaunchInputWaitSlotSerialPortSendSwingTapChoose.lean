import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLocate

/-! Every positive turn on a finite patch has a first
marker. The selected comparison determines exactly whether
the read stops there at depth one or proceeds farther. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap

variable {z : Row} {d n t : Nat}

theorem find (l : 0<n) (v : z (atDepth (22+n))=true) :
    ∃d : Nat,d≤n ∧ Has z d := by
  let y : Row := fun i => z (i-22)
  have e (j : Nat) : y (atDepth j)=z (atDepth (22+j)) := by
    unfold y;rw [show atDepth j-22=atDepth (22+j) by unfold atDepth;omega]
  obtain ⟨d,p,q,g,h⟩ := Depth.first (y:=y) n l ((e n).trans v)
  exact ⟨d,q,p,(e d).symm.trans g,fun j a b => (e j).symm.trans (h j a b)⟩

theorem generated (h : Active z) (b : Port.Stops z n) (l : 2≤t) :
    ∃d : Nat,d≤n+2*t-22 ∧ Has (Bridge.east z t) d := by
  obtain ⟨m,u,v,a,c⟩ := last h b
  have e : Bridge.east z t (atDepth (22+(m+2*t-22)))=true := by
    rw [Bridge.east,Order.shift,
      show 2*↑t+atDepth (22+(m+2*t-22))=atDepth m by unfold atDepth;omega]
    exact (Input.boundary a c t).1
  obtain ⟨d,q,g⟩ := find (by omega) e
  exact ⟨d,by omega,g⟩

theorem distinct {e : Nat} (g : Has z d) (h : Has z e) : d=e := by
  rcases Nat.lt_trichotomy d e with l|q|l
  · have b := h.clear d g.pos l
    rw [g.one] at b;contradiction
  · exact q
  have b := g.clear e h.pos l
  rw [h.one] at b;contradiction

theorem shortest (g : Has z d) : d=1 ↔ z (atDepth 23)=true := by
  constructor
  · rintro rfl;exact g.one
  intro l
  exact distinct g ⟨by decide,l,fun _ p q => by omega⟩

theorem branch (h : Active z) (g : Has (turn z (n+1)) d) :
    let a := regs (turn z n)
    d=1 ↔ a.c=Nor.Mux.pick a.a := by
  dsimp only
  rw [shortest g,←(execute h n).2,(live h n).2]
  exact (show ∀a b : Bool,(a ^^ !b)=true ↔ a=b by decide) _ _

theorem chosen (h : Active z) (f : Stops z) (n : Nat) :
    let y := turn z (n+1)
    let a := regs (turn z n)
    ∃d : Nat,Has y d ∧ First y (lag d) ∧ address y (lag d)=d ∧
      (d=1 ↔ a.c=Nor.Mux.pick a.a) := by
  obtain ⟨m,b⟩ := f
  obtain ⟨d,_,g⟩ := generated (t:=period*(n+1)) h b (by unfold period;omega)
  exact ⟨d,g,(hit g).1,(hit g).2,branch (n:=n) h g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
