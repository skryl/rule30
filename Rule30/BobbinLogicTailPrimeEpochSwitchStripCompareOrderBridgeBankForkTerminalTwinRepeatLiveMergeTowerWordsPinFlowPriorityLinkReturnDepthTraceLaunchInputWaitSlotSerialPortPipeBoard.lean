import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortPipeMeter

/-! A literal inlet and any finite packet prefix on zeros.
The first four m cells are the encoding of the complete
updated m-packet prefix after every two-tick sweep. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
open Use (cell)

def board (e : Bool) (v : Stream) := mount (fun j => if j=atDepth 3 then e else false) 3 v

def start (e : Bool) (p : Program) (m : Nat) := board e (finite p m)

theorem quiet (e : Bool) (v : Stream) (t : Nat) (j : Int) (l : atDepth 3<j) :
    Bridge.east (board e v) t j=false := by
  induction t generalizing j with
  | zero => rw [Bridge.zero,board,mount,if_neg (by omega),if_neg (by omega)]
  | succ t ih => rw [Bridge.stepEast,ih _ l,ih _ (by omega),ih _ (by omega)];rfl

theorem pin (e : Bool) (v : Stream) (t : Nat) : cell (board e v) t 3=e := by
  rw [cell]
  induction t with
  | zero => rw [Bridge.zero,board,mount,if_neg (by omega),if_pos rfl]
  | succ t ih =>
    rw [Bridge.stepEast,ih,quiet _ _ _ _ (by omega),quiet _ _ _ _ (by omega)]
    cases e <;> rfl

theorem constant (e : Bool) (v : Stream) (t : Nat) : state (board e v) t 0=inlet e := by
  rw [state,pin,cell,cell,cell,quiet _ _ _ _ (by decide),
    quiet _ _ _ _ (by decide),quiet _ _ _ _ (by decide)]
  rfl

theorem evolution (e : Bool) (v : Stream) (n : Nat) :
    word (board e v) (2*n) 0=rounds e (packet v) n := by
  have g := execute (a:=board e v) (t:=0) (r:=0) (n:=n) (e:=e)
    (fun _ _ => constant _ _ _)
  rw [Nat.zero_add] at g
  rw [g,word,board,mounted]

theorem emptyOutside (e : Bool) (p : Program) (m : Nat) (j : Int)
    (l : j<atDepth (3+4*m) ∨ atDepth 3<j) : start e p m j=false := by
  rw [start,board,mount]
  split
  · rw [finite,if_neg (by unfold atDepth at *;omega)]
  rw [if_neg (by unfold atDepth at *;omega)]

theorem same (e f : Bool) (p : Program) (m : Nat) (j : Int) (l : j≠atDepth 3) :
    start e p m j=start f p m j := by simp [start,board,mount,l]

theorem forever (e : Bool) (p : Program) (m n : Nat) :
    ∀i : Nat,i<m → word (start e p m) (2*n) 0 i=rounds e p n i := by
  rw [start,evolution]
  induction n with
  | zero => exact finiteCorrect p m
  | succ n ih =>
    rw [rounds,rounds]
    exact (firstSame _).mpr ih

theorem simultaneous (e : Bool) (p : Program) (m n : Nat) :
    Same (tape (start e p m) (2*n) 3) (finite (rounds e p n) m) (4*m) := by
  apply (length _).mpr
  intro j l
  rw [finiteCorrect _ _ _ l]
  exact forever e p m n j l

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Pipe
