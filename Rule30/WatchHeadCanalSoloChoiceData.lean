import Rule30.WatchHeadCanalSoloChoicePath

/-! Thirteen disjoint input cylinders cover all 512 values of
the nine cells east of a low. The high ignores all nine. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Edge (endWidth roll_first)
open Triple (validStep nextStep)
open Retry (Ready slot)
open Mode

structure Ticket where
  bits : Nat
  value : Nat
  mode : Mode
  steps : List Nat

def tickets : List Ticket :=
  [⟨3,0,quick,  [67,61,53,49,44]⟩,
   ⟨3,4,direct, [70,62,60,56,52]⟩,
   ⟨5,2,direct, [72,65,60,56,52]⟩,
   ⟨9,18,Mode.late,  [73,71,68,61,56]⟩,
   ⟨9,274,direct,[78,72,66,62,56]⟩,
   ⟨8,146,direct,[74,69,64,58,54]⟩,
   ⟨7,82,Mode.late,  [73,71,68,61,56]⟩,
   ⟨6,50,Mode.late,  [73,71,68,61,56]⟩,
   ⟨4,10,direct,[72,65,60,56,52]⟩,
   ⟨5,6,direct, [72,65,60,56,52]⟩,
   ⟨5,22,direct,[73,65,61,56,52]⟩,
   ⟨4,14,direct,[72,65,61,56,52]⟩,
   ⟨1,1,quick,  [67,61,53,49,44]⟩]

def postpone (s : Nat) : Bool := s%64 == 50 || s%128 == 82 || s%512 == 18

def Ticket.verifies (a : Ticket) :=
  decide (a.bits≤9 ∧ a.steps.length=5 ∧ a.mode.inhibit=false) &&
    path (72+a.bits) (join 1 72 (input false) a.value) a.steps a.mode.width a.mode.word

def Ticket.accepts (s : Nat) (a : Ticket) :=
  agree a.bits s a.value && (a.mode.prompt != postpone s)

theorem allChecked : tickets.all Ticket.verifies=true := by decide +kernel
theorem covered : ∀s : Fin 512,tickets.any (Ticket.accepts s.val)=true := by decide +kernel
theorem lateCount : ((List.range 512).filter postpone).length=13 := by decide +kernel

theorem high : path 72 (input true) [66,61,55,50,46] Mode.control.width Mode.control.word=true :=
  by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
