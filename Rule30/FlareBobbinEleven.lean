import Rule30.FlareBobbinTwoResult
import Rule30.ForwardLoomBobbinRelay
import Rule30.CompassQueueFlareResendTrainQuiet

/-! The two-bank installation builds an upper receiver on a neutral chain. All 94 live boards meet the quiet side of the wire interface. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open ForwardLoom.Bobbin (source)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Resend.Rise (Chain sealedAt Neutral)
open Ruler (frame)
open Fast (Clock Top)
variable {k j : Nat}

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- A direct test of the two bits of information needed to build a chain. -/
def pending (y : Nat) :=
  let z := Rounds.walk y 9
  z.testBit 9 && !(shield 10).testBit ((z>>>10)%512)

private theorem check : ∀ q : Digit,∀ j : Item,∀ i : Fin 7,
    Rounds.waits pending i.val (fuel q j)=true := by decide +kernel

variable (n : Nat) (q : Digit) (m : Item)

theorem neutral : Neutral (board n q m) n := by
  intro i l
  obtain ⟨y,g,u,v,_⟩ := Rounds.through (socket n q m).rest.ready.armed
    (top n q m) (check q m ⟨i,by omega⟩)
  simp only [pending,Bool.and_eq_true,Bool.not_eq_true'] at g
  have p := Rounds.path u v (show 9≤11 by decide)
  rw [←run_add] at p
  constructor
  · rw [opened]
    exact fun b => Bool.false_ne_true (b.symm.trans ((p 9).trans g.1))
  intro e
  have h := e.2
  rw [show gate (n+1)=site n+↑(10:Nat) by unfold gate site;omega,
    Rounds.packed (p.higher 10)] at h
  exact Bool.false_ne_true (g.2.symm.trans h)

theorem chain : Chain (board n q m) n 1 29 :=
  .step (.start (socket n q m).rest) (neutral n q m) (.inl rfl) (rest n q m)

theorem protectedRun (g : ¬drains (init q m)) :
    ForwardLoom.Bobbin.Machine.protectedRun (board n q m) n :=
  .inr ⟨1,29,0,chain n q m,by intros;omega,by
    rw [sealedAt,←run_add];exact shielded n q m g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven
