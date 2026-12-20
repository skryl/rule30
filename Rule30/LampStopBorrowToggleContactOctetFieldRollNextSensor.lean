import Rule30.LampStopBorrowToggleWriteFinite
import Rule30.LampStopBorrowToggleContactOctetFieldRollCause

/-!
A forbidden seven-cell word observed throughout all supported
stationary commands. This will separate the moving arithmetic
marker from the continuation's own stationary readout.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 20000

def core (a b : Word) (t : Nat) :=
  (List.range 7).all fun i=>Watch.sensor a b t i == (0x68:Nat).testBit i

private theorem seam : ∀u s op : Bool,∀t : Fin 24,
    core (Rule30.LampStop.Borrow.Toggle.pulse u s 3) (Rule30.LampStop.Borrow.Toggle.pulse op (s ^^ u) 0) t.val=false := by decide +kernel

private theorem ordinary : ∀op s : Bool,∀i : Fin 3,∀t : Fin 24,
    core (Rule30.LampStop.Borrow.Toggle.pulse op s i.castSucc) (Rule30.LampStop.Borrow.Toggle.pulse op s i.succ) t.val=false := by decide +kernel

private theorem into : ∀s : Bool,∀t : Fin 24,
    core (Rule30.LampStop.Borrow.Toggle.pulse true s 0) Write.erased t.val=false := by decide +kernel

private theorem out : ∀u : Bool,∀t : Fin 24,
    core Write.erased (Rule30.LampStop.Borrow.Toggle.pulse false u 2) t.val=false := by decide +kernel

private theorem inner (c : Write.Cmd) (s : Bool) (i : Fin 3) (t : Fin 24) :
    core (Write.part c s i.castSucc) (Write.part c s i.succ) t.val=false := by
  rcases c with ⟨_|_,u⟩
  · exact ordinary u s i t
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact into s t
  · exact out u t
  exact ordinary false u 2 t

theorem forbidden (f : Write.Input) (s : Bool) (n t : Nat) (l : t<24) :
    core (Write.record f s n) (Write.record f s (n+1)) t=false := by
  let k := n/4
  by_cases z : n=4*k
  · obtain ⟨u,d,a,b⟩ := Write.previous f s k
    rw [z,a,show Write.record f s (4*k+1)=_ from Write.segment f s k 0,Write.start,b]
    exact seam _ _ _ ⟨t,l⟩
  let i : Fin 3 := ⟨n-4*k-1,by unfold k at *;omega⟩
  rw [show n=4*k+i.castSucc.val+1 by simp only [Fin.coe_castSucc];unfold i k at *;simp only;omega,
    Write.segment f s k i.castSucc,
    show 4*k+i.castSucc.val+1+1=4*k+i.succ.val+1 by simp;omega,Write.segment f s k i.succ]
  exact inner _ _ i ⟨t,l⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
