import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekWireRelayReturn

/-! An arbitrary packet computation starts from the actual
physical control and four independent remote inputs. The same
finite layout works without any change between launches. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
open Use (cell)

def Starts (z : Row) (h : Nat) (r : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  let t := moment h
  let d := place h
  cell z t d=r ∧ Port.Pipe.Stores z t d p m ∧
    (∀i : Nat,i≤m → Stage z h r p m i) ∧
    (∀i : Nat,i<m → Port.Pipe.head (Port.Pipe.memory z t d i) 0=p i ∧
      Port.Pipe.carry z t d (i+1)=Port.Pipe.apply (Port.Pipe.carry z t d i) (p i))

def Runs (z : Row) (h n : Nat) (e x y c a : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  let t := count (cycle h m) n
  Wire.Runs z (rank h) t e x y false c ∧
    Starts (visit z h m n) h (select (written (sample z 2 t) 6) x y c a) p m

variable {h m : Nat} {z : Row} {e x y c a : Bool} {p : Port.Pipe.Program}
variable (w : Aligned h m)
include w

theorem start (q : Ready z h e x y c a) (s : Port.Pipe.Stores z 0 (place h) p m) :
    Starts z h (select e x y c a) p m :=
  ⟨remote q,stored q w s,running q w s,fun i l => ⟨(next q w s i l).1,(next q w s i l).2.1⟩⟩

theorem physical (e x y c a : Bool) (p : Port.Pipe.Program) (n : Nat) :
    Runs (load h e x y c a p m) h n e x y c a p m := by
  have f := prior (active h e x y c a p m) h m n
  have s := literal h e x y c a p m
  have u := Wire.live (input h e x y c a p m)
    (n:=count (cycle h m) n) (given f s)
  have g := complete f s (ready _ _ _ _ _ _ _)
  refine ⟨u,?_⟩
  rw [u.2.2.1]
  exact start w g (memory f (stores h e x y c a p m))

omit w in
theorem all (m limit : Nat) :
    ∃h : Nat,limit<deep h ∧ ∀e x y c a : Bool,∀p : Port.Pipe.Program,
      let z := load h e x y c a p m
      Active z ∧ Stops z ∧ Starts z h (select e x y c a) p m ∧
        ∀n : Nat,Runs z h n e x y c a p m := by
  have q := aligned m limit
  exact ⟨_,unbounded m limit,fun e x y c a p =>
    ⟨active _ _ _ _ _ _ _ _,stops _ _ _ _ _ _ _ _,
      start q (ready _ _ _ _ _ _ _) (stores _ _ _ _ _ _ _ _),physical q e x y c a p⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek.Wire.Relay
