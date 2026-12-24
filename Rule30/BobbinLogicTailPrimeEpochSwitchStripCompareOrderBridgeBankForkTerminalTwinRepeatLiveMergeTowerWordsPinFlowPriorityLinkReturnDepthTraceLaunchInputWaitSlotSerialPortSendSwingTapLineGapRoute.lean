import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGapMode

/-! A common input may hold arbitrary data beyond any
chosen generated marker. One literal change routes reads
between that marker and depth seven, on every visit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap

def raise (a : Row) := Use.Range.setBit a (-55) true

def atVisit (a : Row) (k n : Nat) := next a 2 (visitAt k n)

structure Read (a : Row) (d : Nat) : Prop where
  mark : Has a d
  signal : First a (lag d)
  position : address a (lag d)=d
  action : written a d=(target a d ^^ payload a d)

theorem distant (k : Nat) : 8+k≤depth source (3+k) := by
  induction k with
  | zero => rw [Nat.add_zero,Nat.add_zero,levelThree];decide
  | succ k ih =>
    have q := increase prepared.active prepared.blank (3+k)
    rw [show 3+(k+1)=3+k+1 by omega];omega

theorem other (a : Row) (j : Int) (l : j≠ -55) : raise a j=a j := by
  rw [raise,Use.Range.setBit,if_neg l]

theorem modes {a : Row} {k : Nat} (f : Free source (3+k) a) :
    Mode a false ∧ Mode (raise a) true := by
  have p := distant k
  have b : Match a source (-56) := fun j l => f j (by unfold atDepth;omega)
  exact ⟨⟨fun j l => b j (by omega),(b _ (by decide)).trans baseMode.2⟩,
    ⟨fun j l => (other a j (by omega)).trans (b j (by omega)),by
      rw [raise,Use.Range.setBit,if_pos rfl]⟩⟩

theorem readAt {a : Row} {k : Nat} (f : Free source (3+k) a) (n : Nat) :
    Read (atVisit a k n) (depth source (3+k)) ∧ Read (atVisit (raise a) k n) 7 := by
  obtain ⟨_,v⟩ := modes f
  have g := available prepared f n
  have r := atLevel prepared g
  have s := (linkMode v (visitAt k n)).2.2.2.mpr rfl
  refine ⟨?_,s,(hit s).1,(hit s).2,Tap.xor s (enabled prepared
    (available prepared (upper v) _))⟩
  rw [atVisit,date]
  exact ⟨r,(hit r).1,(hit r).2,write prepared g⟩

theorem switched {a : Row} {k : Nat} (f : Free source (3+k) a) (n : Nat) :
    let m := visitAt k n
    written (sample (raise a) 1 (2*m)) 5=(!written (sample a 1 (2*m)) 5) ∧
    command (sample (raise a) 2 m) 6=(!command (sample a 2 m) 6) ∧
    Read (atVisit a k n) (depth source (3+k)) ∧ Read (atVisit (raise a) k n) 7 := by
  obtain ⟨u,v⟩ := modes f
  obtain ⟨w,c,_,_⟩ := transmitted u v (visitAt k n)
  exact ⟨w,c,readAt f n⟩

theorem distinct (k n : Nat) :
    Read (atVisit source k n) (depth source (3+k)) ∧ Read (atVisit high k n) 7 :=
  readAt (k:=k) (a:=source) (fun _ _ => rfl) n

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
