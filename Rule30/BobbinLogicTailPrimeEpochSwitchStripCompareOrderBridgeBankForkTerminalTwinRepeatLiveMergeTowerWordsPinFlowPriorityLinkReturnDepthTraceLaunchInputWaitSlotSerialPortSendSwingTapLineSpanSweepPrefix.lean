import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineSpanSweepCycle

/-! All words have a uniform inverse. At every finite
width, agreement of complete inputs through that width
is equivalent to agreement after any number of visits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep

def Same (a b : Config) (m : Nat) :=
  a.1=b.1 ∧ ∀i : Nat,i<m → a.2 i=b.2 i

def rewind (z : Row) (j : Nat) (s : Config) : Nat → Config
  | 0 => s
  | n+1 => rewind z j (back z j s) n

theorem prior (z : Row) (j : Nat) (s : Config) (n : Nat) :
    rewind z j (history z j s n) n=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,rewind,undo,ih]

theorem scanned (z : Row) (j m t : Nat) (e : Bool) (p q : Word) :
    (∀i : Nat,i<m → scan z j e p t i=scan z j e q t i) ↔ (∀i : Nat,i<m → p i=q i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [scan]
    exact (Port.Pipe.firstSame _).trans ih

theorem common (z : Row) (j m : Nat) (s r : Config) :
    Same (next z j s) (next z j r) m ↔ Same s r m := by
  obtain ⟨u,p⟩ := s
  obtain ⟨v,q⟩ := r
  by_cases l : u=v
  · subst v
    exact and_congr (iff_of_true rfl rfl) (scanned z j m (ticks j) u p q)
  simp [Same,next,l]

theorem all (z : Row) (j m n : Nat) (s r : Config) :
    Same (history z j s n) (history z j r n) m ↔ Same s r m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history,history,common,ih]

variable {z a b : Row} {j : Nat} (h : Seed z) (f : In z j a)
include h f

theorem retained (n : Nat) :
    rewind z j (view z (window a j n) j) n=view z a j := by
  rw [execute h f,prior]

theorem prefixLaw (g : In z j b) (n m : Nat) :
    Same (view z (window a j n) j) (view z (window b j n) j) m ↔
      Same (view z a j) (view z b j) m := by
  rw [execute h f,execute h g,all]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Span.Sweep
