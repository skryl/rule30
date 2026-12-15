import Rule30.DoubleTapePentColumnPrefix

/-! A single fixed temporal word reports precisely the zero outputs of
a stream of tested commands. Windows may straddle two commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
variable {p : Stream} {v : Loop} {i t u : Nat} {s q : State} {x : Row}

def Checked (p : Stream) := ∀ i,∃ u,Tested (p i) u

theorem Checked.regular (c : Checked p) : Flash.Regular 10 p :=
  fun i => let ⟨_,a⟩ := c i;a.cost

theorem Checked.view (c : Checked p) (d : Tested (p i) u)
    (h : Stream.Ready p i x s) (l : t<6576) :
    trace x t=pattern u ((p i).next s) t := by
  rw [pattern]
  split
  · exact d.load h.prepared _ ‹_›
  rename_i b
  rw [Beat.clock,show Beat.period true=6566 by rfl]
  by_cases e : t<6566
  · rw [if_neg (by omega)]
    exact later c.regular h (by omega) e
  obtain ⟨w,k⟩ := c (i+1)
  have v := h.step.2
  rw [Loop.period,d.cost,show 5836+73*10=6566 by rfl] at v
  have g := k.load v.prepared (t-6566) (by omega)
  rw [trace,←run_add,Nat.add_sub_of_le (by omega)] at g
  rw [if_pos ⟨rfl,by omega⟩,trace,g]
  exact k.start ⟨t-6566,by omega⟩

theorem Checked.pass (c : Checked p) (h : Stream.Ready p i x s) (l : t<6566) :
    Beat.alarm x t ↔ (p i).next s=0 ∧ t=1250 := by
  obtain ⟨u,d⟩ := c i
  rw [←d.toClean.read _ l]
  apply forall_congr'
  intro j
  rw [c.view d h (by omega)]

theorem Checked.events (c : Checked p) (s : State) (t : Nat) :
    Beat.alarm (Stream.input p s) t ↔ ∃ i,t=6566*i+1250 ∧ Stream.state p s (i+1)=0 := by
  have a (j k : Nat) (l : k<6566) :
      Beat.alarm (Stream.input p s) (6566*j+k) ↔ Stream.state p s (j+1)=0 ∧ k=1250 := by
    have b := (Stream.execute p s j).1
    rw [c.regular.clock] at b
    rw [Beat.alarm,←Beat.hears_add]
    exact c.pass b l
  constructor
  · have e := a (t/6566) (t%6566) (by omega)
    rw [Nat.div_add_mod] at e
    intro g
    have r := e.mp g
    exact ⟨t/6566,by omega,r.1⟩
  rintro ⟨j,rfl,h⟩
  exact (a j 1250 (by decide)).mpr ⟨h,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
