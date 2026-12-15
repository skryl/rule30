import Rule30.DoubleTapePentColumnWindow

/-! A change in the eastern end of a written packet cannot alter an earlier
site −535 reading. Nonzero packets agree right through the next return. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
variable {x y z : Row} {s q : State} {p : Stream} {v : Loop} {t i : Nat}

theorem same (h : Flash.Regular 10 p) (a : Stream.Ready p i x q)
    (b : Stream.Ready p i y q) (t : Nat) : trace x t=trace y t := by
  induction t using Nat.strongRecOn generalizing i x y q with
  | ind t ih =>
    by_cases l : t<1118
    · exact early (h i) a.prepared b.prepared l
    by_cases u : t<6566
    · rw [later h a (by omega) u,later h b (by omega) u]
    have e := ih (t-6566) (by omega) a.step.2 b.step.2
    rw [trace,trace,←run_add,←run_add,Loop.period,h i,
      show 5836+73*10+(t-6566)=t by omega] at e
    exact e

theorem Answer.before (a : Answer x z s) (b : Answer y z q) (l : t<455) :
    trace x t=trace y t := by
  have g := shield (qs:=commands) (z:=fill 464 z) Pent.safe a.base b.base
    (-227) (by decide) (t:=t) l
  change run (fun i => x (i-308)) t (-227)=run (fun i => y (i-308)) t (-227) at g
  rw [Recurrent.translate,Recurrent.translate] at g
  exact g

theorem Answer.same {r : Row} (a : Answer x z s) (b : Answer y z q)
    (l : LeftEq z (v.make r)) (e : s=0 ↔ q=0) (u : t<5903) :
    trace x t=trace y t := by
  by_cases k : t<455
  · exact a.before b k
  have eq (d : State) (w : Row) (f : Answer w z d) :
      trace w t=if t+663=1253 then decide (d=0) else Beat.strip true false 1 true (t+663) := by
    have h := (f.late l (t:=t+663) (by omega) (by omega)).trans (exceptional (by omega))
    rwa [Nat.add_sub_cancel] at h
  rw [eq _ _ a,eq _ _ b,decide_eq_decide.mpr e]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
