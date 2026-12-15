import Rule30.DoubleTapePentRadixSerialSplice
import Rule30.DoubleTapePentRadixClockExample

/-!
Two successive reads of one site. Changing the head alone or
the tail alone selects two different permanent pulse trains.
Changing both restores every reading of the observed column.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial.Demo
open Beat (trace)
set_option Elab.async false

abbrev cycle := Example.cycle
def pass (n : Nat) := 2*n+1
def read (n : Nat) := run Clock.Demo.start (moment (pass n))
def resultAt (n : Nat) (a b : Bool) := column cycle Block.one.phase (pass n) a b
def initial (n : Nat) (d : Bool) := Clock.alternate cycle (if d then pass n+1 else pass n)

theorem live (n : Nat) : Clock.state cycle Block.one.phase (pass n)=2 := by
  have h := Clock.represents cycle .one (pass n)
  rw [Example.word,if_neg (by unfold pass;omega)] at h
  exact h

theorem port (n : Nat) : read n=portAt cycle Block.one.phase (pass n) := by
  rw [read,Clock.Demo.start,Clock.built];rfl

theorem contact (n : Nat) : Contact (read n) (between cycle (pass n)) := by
  rw [port];exact opened (live n)

theorem delay (n : Nat) : read n=run (Clock.Demo.current (pass n)) 5 := by
  rw [read,Clock.Demo.current,←run_add,Clock.date,moment]

theorem generated (n : Nat) :
    let w := Clock.Demo.current (pass n)
    w (-253)=false ∧ w (-250)=true ∧
    read n (-252)=w (-253) ∧ run (read n) 1 (-252)=w (-250) := by
  have g := Clock.Demo.serial (pass n)
  rw [Example.side,decide_eq_true (by unfold pass;omega)] at g
  exact ⟨g.1,g.2.1,(contact n).fifo.1.trans g.1.symm,(contact n).fifo.2.trans g.2.1.symm⟩

theorem head (n : Nat) :
    (∀ j,put true (read n) j≠read n j ↔ j= -252) ∧
      entered (read n) true true=run (put true (read n)) 1 := by
  refine ⟨put_one (by rw [(contact n).read];decide),?_⟩
  rw [entered,put_same ((contact n).next true)];rfl

theorem last (n : Nat) :
    put false (read n)=read n ∧
      ∀ j,entered (read n) false false j≠run (read n) 1 j ↔ j= -252 := by
  have e := put_same (contact n).read
  refine ⟨e,?_⟩
  rw [entered,second,e]
  exact put_one (by rw [(contact n).fifo.2];decide)

theorem marked (n : Nat) : Clock.mark cycle (pass n)=true ∧
    cycle.rulesAt (pass n)=.empty := by
  rw [Clock.mark,show cycle.size=2 by rfl,Example.rule]
  unfold pass
  rw [if_neg (by omega),decide_eq_true (by omega)]
  exact ⟨rfl,rfl⟩

theorem route (n : Nat) (a b : Bool) :
    out cycle (pass n) a b=if a=b then Clock.marker (!a) else 4 := by
  rw [out,Clock.turnAt,(marked n).1,(marked n).2]
  cases a <;> cases b <;> rfl

theorem station (n : Nat) (a b : Bool) :
    Stream.Ready (Clock.stream cycle) (pass n+1) (run (entered (read n) a b) 6015)
      (if a=b then Clock.marker (!a) else 4) := by
  rw [←route]
  exact (contact n).send a b

theorem quiet (n : Nat) {a b : Bool} (d : a≠b) (t : Nat) :
    resultAt n a b t=run Clock.Demo.start t (-535) := by
  rw [resultAt,Clock.Demo.start,Clock.built]
  cases a <;> cases b
  · contradiction
  · exact unchanged (live n) t
  · exact reversed (live n) t
  contradiction

theorem silent (n : Nat) {a b : Bool} (d : a≠b) (t : Nat) :
    ¬PeriodTest.Pulse.complete (resultAt n a b) t := by
  have g : resultAt n a b=Clock.signal cycle Block.one := funext (quiet n d)
  rw [g]
  exact fun h => Clock.Demo.running ((Clock.uniform cycle .one).mpr ⟨t,h⟩)

theorem marker_state (n : Nat) (d : Bool) :
    Clock.sample cycle (initial n d) (pass n)=out cycle (pass n) d d := by
  rw [route,if_pos rfl]
  change Clock.state cycle (initial n d) (pass n+1)=_
  rw [initial,Clock.alternate_run]
  cases d
  · simp [Clock.tick,(marked n).1]
  simp

theorem phases (n j : Nat) (d : Bool) :
    events cycle Block.one.phase (initial n d) (pass n) j=0 ↔
      pass n≤j ∧ ((j-pass n)%4<2 ↔ d=true) := by
  rw [events]
  by_cases e : j<pass n
  · rw [if_pos e]
    have f : Clock.sample cycle Block.one.phase j≠0 :=
      Clock.quiet (fun u => Clock.Demo.running ⟨j+1,u⟩)
    exact iff_of_false f (fun a => by omega)
  rw [if_neg e]
  change Clock.state cycle (initial n d) (j+1)=0 ↔ _
  rw [initial,Clock.alternate_run,Clock.marker_zero]
  have u (a b : Bool) : (a ^^ b)=false ↔ a=b := by cases a <;> cases b <;> decide
  rw [u,Clock.turn,Clock.turn,show cycle.size=2 by rfl,decide_eq_decide]
  unfold pass at *
  cases d <;> simp <;> omega

theorem pulse (n : Nat) (d : Bool) (t : Nat) :
    PeriodTest.Pulse.complete (resultAt n d d) t ↔
      ∃ j,t=6566*j+6034 ∧ pass n≤j ∧ ((j-pass n)%4<2 ↔ d=true) := by
  rw [resultAt,Serial.pulse (live n) (marker_state n d)]
  simp only [phases]

def first (n : Nat) (d : Bool) := 6566*(pass n+(if d then 0 else 2))+6034

theorem first_report (n : Nat) (d : Bool) :
    PeriodTest.Pulse.complete (resultAt n d d) (first n d) ∧
      ∀ t<first n d, ¬PeriodTest.Pulse.complete (resultAt n d d) t := by
  constructor
  · rw [pulse]
    refine ⟨pass n+(if d then 0 else 2),rfl,?_⟩
    cases d <;> simp <;> omega
  intro t l h
  obtain ⟨j,a,b,c⟩ := (pulse n d t).mp h
  unfold first at l
  cases d <;> simp at * <;> omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial.Demo
