import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingNorMuxMachine

/-! Four pairs restore the physical prefix through B.
They complement C both at the read tick and at the raw
block boundary. This identifies the first new marker. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux

def span : Nat := 2097152

theorem restored : Fix Nor.source span (atDepth 23) := by
  obtain ⟨a,f,c⟩ := Nor.states 128
  have e : a=seedBits := Nat.eq_of_testBit_eq (fun i => (c i).symm.trans (initialLane i))
  rw [e] at f
  intro i l
  have b : Frame Nor.source (-48) seedBits := Return.load _ _ _
  have q := (f (i+48).toNat).trans (b (i+48).toNat).symm
  rw [show -48+↑(i+48).toNat=i by unfold atDepth at l;omega] at q
  exact q

theorem full (p : Nat) : Fix (core p) span (atDepth 23) := by
  intro i l
  rw [core,entry,epoch,Bridge.add,Nat.add_comm _ span,←Bridge.add]
  exact carried restored _ _ l

variable {z : Row} (h : Loaded z false)
include h

theorem reset : Fix z span (atDepth 23) := by
  have g := aligned h
  have r := full (phase z)
  intro i l
  by_cases u : atDepth 22<i
  · exact ((carried g span i u).trans (r i l)).trans (g i u).symm
  rw [show i=atDepth 22 by unfold atDepth at *;omega,edge g,r _ (by unfold atDepth;omega)]
  cases core (phase z) (atDepth 22) <;> cases z (atDepth 22) <;> decide

theorem all (n : Nat) :
    atHit z (on n)=iterate (atHit z (on 0)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [program h,ih,iterate]

omit h in
theorem flipFour (r : Register) : (iterate r 4).c=(!r.c) := by
  obtain ⟨⟨r,w,k,b⟩,c⟩ := r
  cases r <;> cases w <;> cases k <;> cases b <;> cases c <;> decide +kernel

theorem complement : Bridge.east z span (atDepth 23)=(!z (atDepth 23)) := by
  have g := (congrArg Register.c (all h 4)).trans (flipFour _)
  simp only [atHit,old,Use.cell,show on 4+4=span+366 by rfl,
    show on 0+4=366 by rfl] at g
  rw [←Bridge.add,edge (reset h)] at g
  exact (show ∀x y b : Bool,(b ^^ (x ^^ y))=(!b) → x=(!y) by decide) _ _ _ g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Nor.Mux
