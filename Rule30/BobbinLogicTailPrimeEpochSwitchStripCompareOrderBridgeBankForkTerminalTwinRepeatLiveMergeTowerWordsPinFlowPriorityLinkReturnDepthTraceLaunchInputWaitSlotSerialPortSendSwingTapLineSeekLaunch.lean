import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSeekClock

/-! The actual depth-six XOR determines whether the depth-eight
marker takes priority. A low answer here selects a remote physical
XOR that supplies the initial carry for arbitrarily many packets. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek

def Action (a : Row) (d n : Nat) (x y : Bool) (p : Port.Pipe.Program) (m : Nat) :=
  let b := sample a 2 n
  let r := Span.receive a 3 n
  Has b 6 ∧ written b 6=(target b 6 ^^ payload b 6) ∧ written b 6=false ∧
  written (sample a 2 (n+1)) 6=true ∧
  Has (Span.receive a 3 (n+1)) 8 ∧
  Has r d ∧ First r (lag d) ∧ address r (lag d)=d ∧
  payload r d=x ∧ target r d=y ∧ written r d=(y ^^ x) ∧
  (∀i : Nat,i≤m → Stage r d p m i) ∧
  (∀i : Nat,i<m → Port.Pipe.head (Port.Pipe.memory r (delay d) (start d) i) 0=p i ∧
    Port.Pipe.carry r (delay d) (start d) (i+1)=
      Port.Pipe.apply (Port.Pipe.carry r (delay d) (start d) i) (p i))

variable {d : Nat} (x y : Bool) (p : Port.Pipe.Program) (m : Nat)

theorem compatible (v : 8<d) : Span.In Gap.source 3 (load Gap.source d x y p m) := by
  rw [Span.In,Gap.levelThree]
  exact fun i l => before x y p m Gap.source d i (by unfold atDepth at *;omega)

theorem launch (v : 8<d) (w : rate (4*m) ∣ delay d) (n : Nat) :
    Action (load Gap.source d x y p m) d (count (repeats d m) n) x y p m := by
  let a := load Gap.source d x y p m
  let t := count (repeats d m) n
  have h := armed x y p m Gap.prepared (d:=d) (by omega) w
  obtain ⟨r,k,l⟩ := relaunch h (again (active x y p m Gap.prepared d) _ n)
  obtain ⟨j,u,c,q⟩ := Span.output (compatible x y p m v) t
  have f : written (sample a 2 t) 6=false := c.symm.trans (r.1.clear 8 (by decide) v)
  have e : written (sample a 2 (t+1)) 6=true := by rw [q,f];rfl
  have near : Has (Span.receive a 3 (t+1)) 8 := by
    refine ⟨by decide,(Span.output (compatible x y p m v) (t+1)).2.2.1.trans e,?_⟩
    intro i a b
    exact Span.clear Gap.prepared (compatible x y p m v) _ a (by rw [Gap.levelThree];exact b)
  obtain ⟨l₁,l₂⟩ := literal x y p m Gap.source d
  refine ⟨j,u,f,e,near,r.1,(hit r.1).1,(hit r.1).2,k.trans l₁,l.trans l₂,?_,
    fun i b => stage r b,fun i b => ⟨(next r b).1,(next r b).2.1⟩⟩
  exact (Tap.xor r.1 r.2.1).trans (by rw [l,k,l₁,l₂])

theorem far (m limit : Nat) :
    ∃d : Nat,8<d ∧ limit<d ∧ rate (4*m) ∣ delay d := by
  let t := rate (4*m)*(limit+6)
  have l : limit+6≤t := by
    have b : 0<rate (4*m) := Nat.pow_pos (by decide)
    exact Nat.le_mul_of_pos_left _ b
  refine ⟨2*t-2,by omega,by omega,limit+6,?_⟩
  change delay (2*t-2)=t
  unfold delay lag;omega

theorem any (m limit : Nat) :
    ∃d : Nat,limit<d ∧ ∀x y : Bool,∀p : Port.Pipe.Program,
      let a := load Gap.source d x y p m
      Active a ∧ Stops a ∧ ∀n : Nat,Action a d (count (repeats d m) n) x y p m := by
  obtain ⟨d,v,l,w⟩ := far m limit
  exact ⟨d,l,fun x y p => ⟨active x y p m Gap.prepared d,⟨_,finite x y p m _ _⟩,
    launch x y p m v w⟩⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Seek
