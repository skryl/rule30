import Rule30.DoubleTapeDispatchPatch
import Rule30.DoubleRelayGuardBatch
import Rule30.TwoFiveFromRay

/-! A finite sequence of guarded binary decrements, an arbitrary
five-state device and one arbitrary-precision base-four debit.
The last borrow launches the recurring physical controller. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
open Rule30.Two.Feedback
set_option Elab.async false

structure Code where
  banks : List Five.OutPort.Batch
  device : Five.Device
  test : Five.State → Bool
  amount : Nat

namespace Code

variable (c : Code)

def input (s : Five.State) := c.test (c.device.action (Five.OutPort.exec c.banks s))
def result (s : Five.State) := c.input s && decide (c.amount=0)
def body :=
  let target := Direction.Cascade.stream 0 (operand c.amount)
  let drive := Five.OutPort.drive c.test
  let tail := Control.Dense.load drive.tape (Five.OutPort.shield target)
  Five.OutPort.compile c.banks (Control.Dense.load c.device.tape tail)

def initial (s : Five.State) : Row := fun i =>
  if i<0 then c.body i else if i<8 then (Five.packet s).testBit i.toNat else false

def gate (x : Row) :=
  Five.OutPort.gate (Recurrent.frame (Five.OutPort.finalRow c.banks x) c.device.cost)

def turns := Five.OutPort.cost c.banks+c.device.cost
def ticks := 13*c.turns+132+8*Direction.Cascade.width c.amount
def offset : Int := 19*c.turns+Five.OutPort.drift c.banks+190
def line : Int := -(16*(Direction.Cascade.width c.amount:Int))-c.offset
def duration := (c.ticks+7)/8
def extra := 8*c.duration-c.ticks

theorem execute (s : Five.State) :
    Five.OutPort.Trace c.banks (c.initial s) s ∧
    Finished (c.gate (c.initial s)) 0 c.amount (c.input s) := by
  let target := Direction.Cascade.stream 0 (operand c.amount)
  let drive := Five.OutPort.drive c.test
  let tail := Control.Dense.load drive.tape (Five.OutPort.shield target)
  have start : Five.Held (c.initial s)
      (Five.OutPort.compile c.banks (Control.Dense.load c.device.tape tail)) s := by
    refine ⟨fun _ hi => if_pos hi,?_⟩
    intro i hi
    rw [initial,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]
  obtain ⟨tr,h⟩ := Five.OutPort.chain start
  obtain ⟨a,b,g⟩ := Five.OutPort.transmit (f:=c.test) (target:=target) (c.device.run h)
  exact ⟨tr,operate a g b⟩

theorem geometry (x : Row) :
    frame x c.ticks=shift (frame (c.gate x) (8*Direction.Cascade.width c.amount)) c.offset := by
  funext i
  have e : c.gate x=fun j => run x (13*c.turns+132) (j-6*c.turns-Five.OutPort.drift c.banks-58) := by
    funext j
    have t : Five.OutPort.finalRow c.banks x=fun i =>
        run x (13*Five.OutPort.cost c.banks) (i-(6*Five.OutPort.cost c.banks+Five.OutPort.drift c.banks)) := by
      funext u
      rw [Five.OutPort.finalRow,Int.sub_sub]
    unfold gate Five.OutPort.gate
    rw [t]
    unfold frame Recurrent.frame
    rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add,
      Recurrent.translate,←run_add,turns]
    congr 1 <;> omega
  have g : c.gate x=shift (frame x (13*c.turns+132)) (-c.offset) := by
    funext j
    rw [e,shift,frame]
    unfold offset
    apply congrArg (run x (13*c.turns+132));omega
  rw [g,move,←Ruler.add,ticks,shift,shift,show i+c.offset+ -c.offset=i by omega]

def align (s : Five.State) := Five.FromRay.install (fun _ => false) 8 c.extra (shift (c.initial s) 8)

theorem aligned (s : Five.State) : frame (c.align s) c.extra=c.initial s := by
  funext i
  by_cases lo : i<8
  · rw [align,Five.FromRay.low _ _ _ _ i lo,shift,Int.sub_add_cancel]
  rw [align,Ruler.same (Five.FromRay.high _ _ _ _) c.extra _ (by omega),
    initial,if_neg (by omega),if_neg lo]
  have z (t : Nat) : frame (fun _ => false) t i=false := by
    have flat (t : Nat) : frame (fun _ => false) t=(fun _ => false) := by
      induction t with
      | zero => rw [Ruler.origin]
      | succ t ih => rw [Ruler.add,ih];funext j;rw [tick];rfl
    rw [flat]
  exact z _

theorem prepared (s : Five.State) :
    Prepared (c.align s) c.line c.duration (c.result s) := by
  have e := (c.execute s).2.2.2.2.moved c.offset
  rw [Prepared,show 8*c.duration=c.extra+c.ticks by unfold extra duration;omega,
    Ruler.add,c.aligned,c.geometry,line,show -(16*(Direction.Cascade.width c.amount:Int))=
      edge 0 (Direction.Cascade.width c.amount) by unfold edge;omega]
  exact e

end Code
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
