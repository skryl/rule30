import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitSlotSerialPortSendSwingTapWrite

/-! The next launch uses the newly computed K, B and C.
The selected address and enable are both live. The two-tick
operation at the first candidate compares C to another bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
open Use (cell)

def permit (a : Nor.Bits) (d : Nat) :=
  if d%2=1 then a.b || a.k else a.b

def front (z : Row) := cell z 2 25

theorem enable (z : Row) (d : Nat) : pass z d=permit (regs z).a d := rfl

theorem direct (z : Row) :
    front z=(target z 1 ^^ Use.Carry.gate (permit (regs z).a 1) (regs z).c (payload z 1)) := by
  have a : Use.Carry.Has z 0 21 (z (-48)) (z (-49)) (z (-50)) (z (-51)) := by
    constructor <;> rw [cell,Bridge.zero] <;> rfl
  have b := Port.operation a
  rw [cell,cell,Bridge.zero] at b
  exact b

variable {z : Row} (h : Active z)
include h

theorem edgeGate (n : Nat) :
    let y := turn z (n+1)
    let a := regs (turn z n)
    front y=(target y 1 ^^
      Use.Carry.gate (permit (Nor.twice a.a) 1) (sent (turn z n)) (payload y 1)) := by
  dsimp only
  rw [direct,(execute h n).1,(live h n).2]
  rfl

theorem route (f : Stops z) (n : Nat) :
    let y := turn z (n+1)
    let a := regs (turn z n)
    ∃d : Nat,Has y d ∧ First y (lag d) ∧ address y (lag d)=d ∧
      (d=1 ↔ a.c=Nor.Mux.pick a.a) ∧
      written y d=(if permit (Nor.twice a.a) d then target y d ^^ payload y d
                   else flip (target y d) (lag d+1)) := by
  obtain ⟨d,g,t,r,e⟩ := chosen h f n
  refine ⟨d,g,t,r,e,?_⟩
  dsimp only
  rw [result g,enable,(execute h n).1]
  rfl

theorem allLevels (f : Port.Stops z 22) (b : z (-48)=true) (i n : Nat) :
    let y := sample z i n
    let d := depth z i
    First y (lag d) ∧ address y (lag d)=d ∧
      written y d=(target y d ^^ payload y d) :=
  ⟨(read h f i n).1,(read h f i n).2,xor (visit h f i n) ((guard h f i n).1.trans b)⟩

theorem unbounded (f : Port.Stops z 22) (b : z (-48)=true) (limit : Nat) :
    ∃i d : Nat,limit<d ∧ limit<lag d ∧ lag d≤block i ∧
      ∀n : Nat,
        let y := sample z i n
        let a := regs (turn z (index i n-1))
        a.c≠Nor.Mux.pick a.a ∧ First y (lag d) ∧ address y (lag d)=d ∧
          written y d=(target y d ^^ payload y d) := by
  let i := 2*limit+2
  have l : 2*limit+2<depth z i := beyond h f i
  refine ⟨i,depth z i,by omega,by unfold lag;omega,duration h f i,?_⟩
  intro n
  refine ⟨?_,allLevels h f b i n⟩
  intro e
  have q := (history h f i n).1.mpr e
  omega

omit h in
theorem liveBlank (w k : Bool) : blank w k true (-48)=true := by
  have q := congrArg (fun r : Nor.Mux.Register => r.a.b)
    (literal w k true false (fun _ => false))
  exact q

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Slot.Serial.Port.Send.Swing.Tap
