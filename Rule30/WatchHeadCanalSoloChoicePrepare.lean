import Rule30.WatchHeadCanalSoloChoiceData

/-! The same gate is present on every input at lap five.
A second generated cell determines the later timing on lows. -/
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

def extra (x : Row) (j : Int) := Plan.Packed.pack (fun i => x (j+↑(72:Nat)+↑i)) 9

variable {x : Row} {j : Int} {b : Bool}

theorem sent (h : Prefix x j 72 (input b)) : x (j+71)=b :=
  (h.packet 71 (by decide)).symm.trans (by cases b <;> decide +kernel)

theorem loaded (h : Prefix x j 72 (input b)) :
    ∃m : Mode,m.staged b (run x 55) (j+5) ∧
      m.inhibit=b ∧ m.prompt=(b || !postpone (extra x j)) := by
  cases b
  · have l : extra x j<512 := Plan.Packed.pack_lt _ _
    obtain ⟨a,u,v⟩ := List.any_eq_true.mp (covered ⟨extra x j,l⟩)
    have w := List.all_eq_true.mp allChecked a u
    simp only [Ticket.verifies,Bool.and_eq_true,decide_eq_true_eq] at w
    change Ticket.accepts (extra x j) a=true at v
    simp only [Ticket.accepts,Bool.and_eq_true,bne_iff_ne] at v
    have e : Has x (j+↑(72:Nat)) 9 (extra x j) := by
      intro i hi;simp [extra,Plan.Packed.pack_bit,hi]
    have z : Prefix x j (72+a.bits) (join 1 72 (input false) a.value) :=
      ⟨h.west,h.packet.append (e.replace w.1.1 v.1)⟩
    have g := walk z w.2
    rw [w.1.2.1] at g
    refine ⟨a.mode,?_,w.1.2.2,?_⟩
    · rw [Mode.staged,←w.1.2.2,Mode.same];exact g
    simpa using Bool.eq_not_of_ne v.2
  refine ⟨Mode.control,?_,rfl,rfl⟩
  rw [Mode.staged,show true=Mode.control.inhibit by rfl,Mode.same]
  exact walk h high

namespace Mode

variable {m : Mode} {p : Bool}

theorem pins (h : m.staged p x j) :
    Retry.Ready x j false ∧ x (j+38)=p ∧ x (j+43)=m.prompt := by
  have z : 44≤m.width := by cases m <;> decide
  refine ⟨h.shorten (by omega) (by cases p <;> cases m <;> decide +kernel),?_,?_⟩
  · exact (h.packet 38 (by omega)).symm.trans (by cases p <;> cases m <;> decide +kernel)
  exact (h.packet 43 (by omega)).symm.trans (by cases p <;> cases m <;> decide +kernel)

end Mode

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
