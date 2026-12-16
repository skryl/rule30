import Rule30.FlareBobbinSingle

/-! The generic installation changes at a single literal tap. A higher receiver starts after 29 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s y : Memory} {k i j t n : Nat}

open ForwardLoom.Bobbin.Fifo (load)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Ruler (frame)

def high (b : Bool) := if b then 0x9357f99953c078 else 0x92e56c642c3278

variable (n : Nat) (b : Bool)

theorem lowRest : Rest (x n b) (site n) := (socket n (initial b)).rest

theorem highTop : Top (u n b) (site (n+1)) (high b) := by
  have f : Rounds.waits (fun z => (Rounds.walk z 7>>>13)==high b) 2 (fuel (initial b))=true := by
    cases b <;> decide +kernel
  obtain ⟨z,g,p,q,_⟩ := Rounds.through (lowRest n b).ready.armed (lowTop n b) f
  have v := (Rounds.path p q (show 7≤11 by decide)).higher 13
  rw [←run_add,show site n+↑(13:Nat)=site (n+1) by unfold site;omega,beq_iff_eq.mp g] at v
  exact v

theorem toggle : Copy.flip (x n false) (site n+32)=x n true :=
  Retry.toggle n (j:=32) (by decide +kernel)

theorem tap4 : (c n b).tap 4=site n+32 :=
  (c n b).locate ((lowTop n b).higher 32) 4 (by
    rw [show (c n b).P=1 from rfl];cases b <;> decide +kernel)

theorem tap7 : (c n b).tap 7=site n+26 :=
  (c n b).locate ((lowTop n b).higher 26) 7 (by
    rw [show (c n b).P=1 from rfl];cases b <;> decide +kernel)

theorem literal : x n b ((c n b).tap 4)=b := by
  rw [tap4,show site n+32=site n+↑(32:Nat) from rfl,lowTop n b 32]
  cases b <;> decide +kernel

theorem slots :
    run (x n b) 129 (site n+155)=false ∧
    run (x n b) 265 (site n+291)=(!b) := by
  have v := (lowTop n b).run 129 26
  have w := (lowTop n b).run 265 26
  rw [frame,show site n+↑(26:Nat)+↑(129:Nat)=site n+155 by omega] at v
  rw [frame,show site n+↑(26:Nat)+↑(265:Nat)=site n+291 by omega] at w
  rw [v,w]
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Single
