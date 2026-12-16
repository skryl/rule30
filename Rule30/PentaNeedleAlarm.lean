import Rule30.PentaNeedleWrites

/-! One free initial bit. A shared moving read of a second-generation
symbol determines an exact stationary alarm, including after a one-cell
intervention on that symbol in either run. -/
namespace Rule30.Penta.Needle.One
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (Verdict movie)
set_option Elab.async false

theorem signal (b : Bool) :
    Verdict (fun v => run (row b) v 2) (!b) 406225 ∧
    Verdict (movie (row b) 2338 203896) b 406225 := by
  have h := Dual.response ready b
  dsimp only at h
  rw [show 2338+3901=6239 by decide,←mounted,place,
    show (199995:Int)+↑(3901:Nat)=203896 by decide,
    show Inverter.due 6239=406225 by decide +kernel] at h
  exact h

theorem alarm (b : Bool) :
    Column.detects (row b) ↔ Halts CTS.next CTS.halted (initial b) := by
  rw [halts,←Bool.not_eq_true']
  exact (signal b).1.detects

theorem flipped (b : Bool) :
    (∃v,Pin.Passage.pair (movie (row b) 2338 203896) v) ↔
    ¬Halts CTS.next CTS.halted (initial b) := by
  rw [(signal b).2.detects,halts]
  cases b <;> decide

theorem heard (b : Bool) (u : Nat) :
    Column.Heartbeat.breaks (row b) u ↔ b=false ∧ 406225=u := by
  have g : run (source b) 6239 (-1571)=b := ready.result b
  rw [mounted,Inverter.heard,g,show Inverter.due 6239=406225 by decide +kernel]

theorem forever : ∀v,run (row true) v 2=Column.Heartbeat.high 0 v :=
  (signal true).1.live rfl

theorem causal (b : Bool) :
    (∀j,row b j=if j=201565 then b else reference j) ∧
    tape b 2=input b ∧ tape b 4=[b] ∧
    run (row b) 2338 203896=b ∧
    (Column.detects (row b) ↔ Halts CTS.next CTS.halted (initial b)) ∧
    Verdict (fun v => run (row b) v 2) (!b) 406225 ∧
    Verdict (movie (row b) 2338 203896) b 406225 :=
  ⟨only b,(generations b).1,(generations b).2.1,contact b,alarm b,signal b⟩

end Rule30.Penta.Needle.One
