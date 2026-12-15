import Rule30.DoubleTapePentRadixSerialLoop
import Rule30.DoubleTapePentRadixClockEdit

/-!
A column observer sees the serial result even in an unfinished
pass. If a second orbit has the same returned label, the two
columns agree from the instant of the last read onwards.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial
open Two.Feedback Control Routing.Op Ruler
open Beat (trace)
set_option Elab.async false

variable {p : Cycle} {s r : State} {i t : Nat} {a b : Bool}

private theorem compare (h : Clock.state p s i=2)
    (q : Clock.sample p r i=out p i a b) (t : Nat) :
    trace (entered (portAt p s i) a b) t=
      trace (run (Clock.board p r) (6566*i)) (551+t) := by
  have u := Clock.live p s i
  have v := Clock.live p r i
  have c := opened h
  by_cases early : t<112
  · rw [←PeriodTest.early (Clock.regular p i) u.prepared v.prepared (by omega),
      trace,trace,run_add]
    have e : run (run (Clock.board p s) (6566*i)) 551=run (portAt p s i) 1 := by
      rw [portAt,←run_add,←run_add,moment]
    rw [e,←c.natural]
    apply light_cone
    intro j _ hj
    rw [entered,entered,put,put,if_neg (by omega),if_neg (by omega),second,second]
    exact light_cone (fun k _ hk => by rw [put,put,if_neg (by omega),if_neg (by omega)])
  by_cases middle : t<6015
  · have z : PeriodTest.Answer (run (run (Clock.board p r) (6566*i)) 663)
        (Clock.tail p i) (Clock.sample p r i) :=
      PeriodTest.output (Clock.regular p i) v.prepared v.2
    rw [q] at z
    have e := (c.answer a b).same z
      (Stream.supply (Clock.stream p) (i+1)) Iff.rfl (t:=t-112) (by omega)
    rw [trace,trace,←run_add,←run_add,Nat.add_sub_of_le (by omega),
        show 663+(t-112)=551+t by omega] at e
    exact e
  have z := Clock.live p r (i+1)
  rw [show Clock.state p r (i+1)=Clock.sample p r i by rfl,q] at z
  have e := PeriodTest.same (Clock.regular p) (c.send a b) z (t-6015)
  rw [trace,trace,←run_add,←run_add,Nat.add_sub_of_le (by omega),
      show 6566*(i+1)+(t-6015)=6566*i+(551+t) by omega] at e
  rw [trace,trace,←run_add]
  exact e

theorem splice (h : Clock.state p s i=2)
    (q : Clock.sample p r i=out p i a b) (l : moment i<t) :
    column p s i a b t=trace (Clock.board p r) t := by
  rw [column,if_neg (by omega),compare h q,trace,←run_add,
    show 6566*i+(551+(t-(moment i+1)))=t by unfold moment at *;omega]
  rfl

def events (p : Cycle) (s r : State) (i j : Nat) :=
  if j<i then Clock.sample p s j else Clock.sample p r j

theorem view (h : Clock.state p s i=2) (q : Clock.sample p r i=out p i a b) :
    PeriodTest.Pulse.View (column p s i a b) (events p s r i) := by
  intro j t lo hi
  rw [events]
  by_cases e : j<i
  · rw [if_pos e,column,if_pos (by unfold moment;omega)]
    exact PeriodTest.Pulse.view (Clock.regular p) s j t lo hi
  rw [if_neg e,splice h q (by unfold moment;omega)]
  exact PeriodTest.Pulse.view (Clock.regular p) r j t lo hi

theorem pulse (h : Clock.state p s i=2) (q : Clock.sample p r i=out p i a b) (t : Nat) :
    PeriodTest.Pulse.complete (column p s i a b) t ↔
      ∃ j,t=6566*j+6034 ∧ events p s r i j=0 := (view h q).complete t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial
