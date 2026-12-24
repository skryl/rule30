import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendProgram

/-! Follow the physical path before and after the turn.
On the eastward part opposite initial controls stay opposite
at every tick, including the computed comparison. On the
westward part the literal control reaches the far target. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
open Use (cell)

theorem east (i p t : Nat) (w : Nat → Bool) :
    cell (board i p true w) t (port i)=(!cell (board i p false w) t (port i)) := by
  have a : Match (board i p true w) (board i p false w) (atDepth (port i)) :=
    fun j l => (only i p w j (by omega)).symm
  rw [cell,cell,edge a,control,control]
  simp

theorem opposite (i s p : Nat) (w : Nat → Bool) :
    comparison (entry (board i p true w) s) (rankDepth i)=
      (!comparison (entry (board i p false w) s) (rankDepth i)) := by
  unfold comparison entry epoch cell
  rw [Bridge.add,Bridge.add]
  exact east _ _ _ _

theorem flight {x : Row} {m p : Nat} (a : Empty x m (m+2*p)) (t : Nat) (l : t<p) :
    cell x t (m+2*t)=x (atDepth m) := by
  have g := scale (clear x (m+2*p)) t
  rw [Nat.one_mul] at g
  rw [front (reference a) a t (by omega),cell,g _ (by unfold atDepth;omega)]
  simp only [base,if_neg (by unfold atDepth;omega : ¬atDepth (m+2*t)≤atDepth (m+2*p)),
    if_neg (by unfold atDepth;omega : ¬atDepth m≤atDepth (m+2*p)),Bool.false_xor,Bool.xor_false]

theorem west {i p n s : Nat} {v : Bool} {w : Nat → Bool}
    (r : ResumeAt (board i p v w) i (target i p+n) s)
    (t : Nat) (l : t<p) :
    cell (state (board i p v w) i s) t (port i+2*t)=v := by
  rw [flight (reload r (gap i p v w)) _ l]
  exact (r.2 _ (by unfold atDepth target;omega)).trans (control i p v w)

theorem route {i p n : Nat} (l : 0<p) (g : Room p n) (j : Nat)
    (v : Bool) (w : Nat → Bool) :
    let s := start i (target i p+n) j
    let b := board i p v w
    let a := state b i s
    Program i s p n v w ∧
    (∀t : Nat,t<p → cell a t (port i+2*t)=v ∧ cell a t (target i p)=w 0) ∧
    cell a p (target i p)=(w 0 ^^ v) := by
  have p0 := always l g i j v w
  have a := recurring (loaded i p v w) (prefixClear i p v w) (target i p+n) j
  exact ⟨p0,fun t u => ⟨west a t u,(p0.sent.untouched t u).trans (targetBit l i v w)⟩,
    p0.sent.toggled.trans p0.output⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send
