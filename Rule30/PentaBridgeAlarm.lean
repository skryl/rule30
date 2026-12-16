import Rule30.PentaBridgeReplay
import Rule30.FlarePinMovie

/-! A stationary 11-clock with a two-sided intervention test. In
both trajectories, changing only the generated singleton at its
physical read reverses the full detector verdict. -/
namespace Rule30.Penta.Bridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (Open movie Verdict)
set_option Elab.async false

theorem route (b : Bool) : Open (row b) 2776 233840 4388 := by
  intro u l
  by_cases e : u=4387
  · subst u
    rw [installed,show 2776+4387=7163 by decide,
      show (233840:Int)-↑(4387:Nat)-1=Inverter.place 7163-1 by rw [place];decide]
    exact (Inverter.control ..).2
  rw [show (233840:Int)-↑u-1=2749-↑u-1+231091 by omega,
    region _ _ _ (by omega)]
  exact gates b u (by omega)

private theorem dock (b : Bool) :
    Pin.Port (run (row b) (2776+4388)) (233840-↑(4388:Nat)) ∧
    Pin.Fits (2776+4388) (233840-↑(4388:Nat)) := by
  rw [installed,show 2776+4388=7163+1 by decide,
    show (233840:Int)-↑(4388:Nat)=Pin.place (7163+1) by decide +kernel]
  exact ⟨Pin.cover _ _ _,Pin.ready _⟩

theorem endpoint (b : Bool) :
    run (row b) (2776+4388) (233840-↑(4388:Nat))=(!b) := by
  rw [installed,show 2776+4388=7163+1 by decide,
    show (233840:Int)-↑(4388:Nat)=Inverter.place 7163-1 by rw [place];decide,
    Inverter.physical,result]

theorem ordinary (b : Bool) :
    Verdict (fun u => run (row b) u 2) (!b) 466065 := by
  have h := Pin.Passage.record (dock b).1 (dock b).2
  rw [endpoint] at h
  exact h

theorem flipped (b : Bool) :
    Verdict (movie (row b) 2776 233840) b 466065 := by
  have h := Pin.Passage.toggle (dock b).1 (dock b).2 (route b)
  rw [endpoint,Bool.not_not] at h
  exact h

theorem alarm (b : Bool) :
    Column.detects (row b) ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [halts,←Bool.not_eq_true']
  exact (ordinary b).detects

theorem toggle (b : Bool) :
    (∃v,Pin.Passage.pair (movie (row b) 2776 233840) v) ↔
    ¬Halts CTS.next CTS.halted (initial b) := by
  rw [(flipped b).detects,halts]
  cases b <;> decide

theorem heard (b : Bool) (u : Nat) :
    Column.Heartbeat.breaks (row b) u ↔ b=false ∧ 466065=u := by
  rw [installed,Inverter.heard,result,show Inverter.due 7163=466065 by decide +kernel]

theorem forever : ∀u,run (row true) u 2=Column.Heartbeat.high 0 u :=
  (ordinary true).live rfl

theorem causal (b : Bool) :
    run (row b) 2776 233840=b ∧
    (Column.detects (row b) ↔ Halts CTS.next CTS.halted (initial b)) ∧
    Verdict (fun u => run (row b) u 2) (!b) 466065 ∧
    Verdict (movie (row b) 2776 233840) b 466065 :=
  ⟨generated b,alarm b,ordinary b,flipped b⟩

end Rule30.Penta.Bridge
