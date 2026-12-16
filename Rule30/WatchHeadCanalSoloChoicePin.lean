import Rule30.WatchHeadCanalSoloChoiceTiming

/-! The generated inhibit pin alone suppresses or enables either
retry. The generated timing pin alone can advance the late one. -/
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

def setPin (x : Row) (i : Int) (p : Bool) : Row := fun a => if i=a then p else x a

namespace Mode
variable {m : Mode} {p : Bool} {x : Row} {j : Int}

theorem replace (h : m.staged p x j) (b : Bool) : m.staged b (setPin x (j+38) b) j := by
  have t : ∀i : Fin m.width, (m.pin b).testBit i.val =
      if i.val=38 then b else (m.pin p).testBit i.val := by
    cases m <;> cases b <;> cases p <;> decide +kernel
  refine ⟨fun i l => by rw [setPin,if_neg (by omega),h.west i l],?_⟩
  intro i hi
  have e := t ⟨i,hi⟩
  simp only at e
  rw [setPin,e,h.packet i hi]
  split <;> split <;> first | rfl | omega

theorem advance (h : m.staged false x j) (a : m.prompt=false) :
    Retry.Ready (run (setPin x (j+43) true) 22) (j+2) true := by
  have e : m=Mode.late := by cases m <;> simp_all only [prompt,Bool.true_eq_false]
  subst m
  have u : Prefix (setPin x (j+43) true) j 56 0xad2880ea9c7f2a := by
    refine ⟨fun i l => by rw [setPin,if_neg (by omega),h.west i l],?_⟩
    intro i hi
    by_cases v : i=43
    · subst i;rw [setPin,if_pos (by omega)];decide +kernel
    rw [setPin,if_neg (by omega),←h.packet i hi]
    exact (show ∀i : Fin 56,i.val≠43 → (0xad2880ea9c7f2a:Nat).testBit i.val=
      (Mode.late.pin false).testBit i.val by decide +kernel) ⟨i,hi⟩ v
  exact walk u (show path 56 0xad2880ea9c7f2a [53,48] 35 (Retry.slot true)=true by decide +kernel)

end Mode

variable {x : Row} {j : Int} {b : Bool}

theorem overridePin (h : Prefix x j 72 (input b)) (l : 137≤j) (p : Bool) :
    Alarm (setPin (run x 55) (j+43) p) ↔ p=false := by
  obtain ⟨m,a,_,_⟩ := loaded h
  rw [show j+43=j+5+38 by omega]
  exact Mode.signal (Mode.replace a p) (by omega)

theorem advance (h : Prefix x j 72 (input false)) (d : postpone (extra x j)=true) :
    Retry.Ready (run (setPin (run x 55) (j+48) true) 22) (j+7) true := by
  obtain ⟨m,a,_,z⟩ := loaded h
  rw [d] at z
  rw [show j+48=j+5+43 by omega,show j+7=j+5+2 by omega]
  exact Mode.advance a z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
