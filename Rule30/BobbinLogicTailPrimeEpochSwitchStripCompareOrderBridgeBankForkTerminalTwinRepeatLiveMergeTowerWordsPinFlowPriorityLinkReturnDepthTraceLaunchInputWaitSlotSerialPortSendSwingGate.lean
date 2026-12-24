import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingFire

/-! At each detected hit the same operands X and true are
present. The input is the preceding comparison. Four ticks
later a marker containing the output appears on ray 16. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
open Use (cell)

def input (z : Row) (t : Nat) := cell z t 8

def result (z : Row) (t : Nat) := cell z (t+4) 16

def Armed (z : Row) (t : Nat) (x u : Bool) :=
  Marker.Ready (Tape.scan z t 8 0) u [(x,true)]

variable {z : Row} {x u : Bool} {m t : Nat}

theorem active (h : Loaded z x) (l : m%32<2) :
    Armed z (instant m) x (signal m) := by
  intro j a
  have b : j<12 := a
  change cell z (instant m) (8+j)=_
  rw [cells h _ _ (by omega) (by omega)]
  have g := gate x ⟨m%32,l⟩ ⟨j,b⟩
  simp only [data,lane,signal,Nat.mod_mod,show m%32%2=m%2 by omega] at g
  exact g

theorem actual (h : Loaded z x) (l : m%32<2) (p : 0<m) :
    Mark (entry z (2*m-1)) 7 ∧
    Armed z (instant m) x (comparison (entry z (2*m-1)) 7) := by
  rw [(earlier h p).2]
  exact ⟨(earlier h p).1,active h l⟩

theorem initialBits (a : Armed z t x u) :
    input z t=u ∧ cell z t 15=x ∧ cell z t 16=true := by
  have e := Marker.literals 4 (by decide) u x true (Marker.prepare false [])
  exact ⟨Marker.Ready.mark a |>.1,(a 7 (by change 7<12;decide)).trans e.2.1,
    (a 8 (by change 8<12;decide)).trans e.2.2⟩

theorem changed (a : Armed z t x u) :
    Marker.Marked (fun j => cell z (t+4) (16+j)) (Marker.gate u x true) := by
  have f : Marker.Ready (Tape.scan z t 8 4) (Marker.gate u x true) [] := by
    rw [Tape.motion]
    exact Marker.Ready.move a
  exact f.mark

theorem computes (a : Armed z t x u) :
    result z t=(cell z t 16 ^^ (input z t && !cell z t 15)) ∧
    result z t=(!u || x) := by
  have g : result z t=Marker.gate u x true := (changed a).1
  obtain ⟨q,f,r⟩ := initialBits a
  rw [q,f,r,g]
  cases x <;> cases u <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing
