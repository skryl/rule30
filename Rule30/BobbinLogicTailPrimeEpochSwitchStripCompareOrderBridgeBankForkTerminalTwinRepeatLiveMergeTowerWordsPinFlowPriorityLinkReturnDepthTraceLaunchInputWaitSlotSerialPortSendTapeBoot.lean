import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendTapeLoad

/-! A computed launch value activates a tape of literal
operands, either directly or after a remote write. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
open Use (cell)
open Marker (Op)

def view (x : Row) (i s p : Nat) := scan (state x i s) p (target i p)

structure Boot (x : Row) (i s p : Nat) (c : Bool) (xs : List Op) : Prop where
  initial : Marker.Ready (view x i s p 0) c xs
  kept : ∀j,0<j → j<Marker.width xs.length →
    view x i s p 0 j=x (atDepth (target i p+j))

variable {i p s : Nat} {v b : Bool} {xs : List Op}

theorem install {c : Bool} (a : cell (state (row i p v b xs) i s) p (target i p)=c)
    (d : ∀j,0<j → j≤fuel xs →
      cell (state (row i p v b xs) i s) p (target i p+j)=
        row i p v b xs (atDepth (target i p+j))) :
    Boot (row i p v b xs) i s p c xs := by
  have h := fits xs
  constructor <;> unfold view scan
  all_goals simp only [Nat.mul_zero,Nat.add_zero]
  case kept => exact fun j l r => d j l (by omega)
  intro j u
  change cell _ _ (_+j)=_
  by_cases e : j=0
  · subst j
    rw [Nat.add_zero,a,(Marker.start c xs).1]
  rw [d j (by omega) (by omega),data _ _ _ _ _ _ (by omega) (by omega)]
  exact Marker.independentTail _ _ _ _ (by omega)

theorem direct (r : ResumeAt (row i 0 v false xs) i (target i 0+fuel xs) s) :
    let x := row i 0 v false xs
    choice x i s=v ∧ Boot x i s 0 (choice x i s) xs := by
  have e := chosen (loaded _ _ _ _) r (by unfold target;omega)
  refine ⟨e.2.1.symm.trans (control _ _ _ _),install ?_ ?_⟩
  · rw [cell,Bridge.zero];exact e.1
  intro j l u
  rw [cell,Bridge.zero]
  exact r.2 _ (by unfold atDepth;omega)

theorem remote (a : Program i s p (fuel xs) v (word b xs)) :
    let x := row i p v b xs
    choice x i s=v ∧ Boot x i s p (b ^^ choice x i s) xs := by
  refine ⟨a.compare,install ?_ a.sent.kept⟩
  refine (a.sent.toggled.trans a.output).trans ?_
  rw [lead,row,a.compare]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Tape
