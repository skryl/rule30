import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapLineGap

/-! Two rows can disagree everywhere west of the alternating
bit. Over two half-periods the discrepancy on the second
western site is exactly preserved, at every starting tick. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
open Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay (Opp)

def difference (a b : Row) (j : Int) (t : Nat) :=
  Bridge.east a t (j-2) ^^ Bridge.east b t (j-2)

def pin (a b : Row) (j : Int) := a (j-1) ^^ b (j-1)

variable {a b : Row} {j : Int} {p : Nat} (h : Match a b (j-1))
include h

theorem motion (t : Nat) :
    difference a b j (t+1)=(difference a b j t ^^
      (pin a b j && !Bridge.east b t j)) := by
  rw [difference,difference,Bridge.stepEast,Bridge.stepEast,
    show j-2+1=j-1 by omega,show j-2+2=j by omega,
    edge h t,carried h t j (by omega),pin]
  exact (show ∀x y u v c : Bool,
    (localRule x (u ^^ c) v ^^ localRule y u v)=((x ^^ y) ^^ (c && !v)) by decide) _ _ _ _ _

variable (o : Opp b j p)
include o

theorem half (t : Nat) :
    (difference a b j (p+(t+1)) ^^ difference a b j (t+1))=
      ((difference a b j (p+t) ^^ difference a b j t) ^^ pin a b j) := by
  have q := o t
  rw [physical,physical] at q
  rw [←Nat.add_assoc,motion h,motion h t,q]
  exact (show ∀x y c v : Bool,((x ^^ (c && !(!v))) ^^ (y ^^ (c && !v)))=
    ((x ^^ y) ^^ c) by decide) _ _ _ _

theorem pairs (s n : Nat) :
    (difference a b j (p+(s+2*n)) ^^ difference a b j (s+2*n))=
      (difference a b j (p+s) ^^ difference a b j s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show s+2*(n+1)=s+2*n+1+1 by omega,half h o,half h o,ih]
    simp

theorem cancel (e : ∃n : Nat,p=2*n) (s : Nat) :
    difference a b j (2*p+s)=difference a b j s := by
  obtain ⟨n,f⟩ := e
  have g := pairs h o s n
  rw [←f,Nat.add_comm s p,←Nat.add_assoc,←Nat.two_mul] at g
  exact (show ∀x y v : Bool,(x ^^ v)=(v ^^ y) → x=y by decide) _ _ _ g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap.Line.Gap
