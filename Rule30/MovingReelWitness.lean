import Rule30.MovingReelPrime

/-! The entire sensor column of a prepared turn is independent
of the free eastern continuation. This includes the gaps between
controlled launches, allowing one contiguous temporal word. -/
namespace Rule30.MovingReel
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Fir (view view_run)
open Ruler (frame)

variable {x y v : Row} {s : Register} {f : CyclicScan.Twin.Update}
    {p : Program} {k t : Nat}

theorem Prepared.earlyTrace {r : Register} (g : Prepared x y s f) (h : Prepared v y r f) (l : t≤1103) :
    run x t (-948)=run v t (-948) := by
  by_cases b : t<463
  · apply light_cone
    intro i _ u
    rw [g.base _ (by omega),h.base _ (by omega)]
  have a := (Nine.sent (y:=cold (Nine.arm 1113
    (Holly.batch (Nine.landing false) (settle.load y)))) g.flying.2).base
  have d := (Nine.sent (y:=cold (Nine.arm 1113
    (Holly.batch (Nine.landing false) (settle.load y)))) h.flying.2).base
  let u := t-463
  have eq (w : Row) : run w t (-948)=
      run (Recurrent.frame (CyclicScan.Twin.after w 216 (-109)) 19) u (-725) := by
    have c := Nine.resumed (CyclicScan.Twin.after w 216 (-109)) (-839) 19 u
    rw [show (-839:Int)+6*↑(19:Nat)= -725 by decide,CyclicScan.Twin.after,
      show ForwardLoom.Braid.view=view by rfl,view_run,←run_add,view,
      show 216+(13*19+u)=t by unfold u;omega] at c
    exact c
  rw [eq x,eq v]
  apply light_cone
  intro i _ r
  rw [a _ (by unfold u at r;omega),d _ (by unfold u at r;omega)]

theorem lateTrace {i j : Holly.Phase} (g : Nine.Launched x 1113 i y)
    (h : Nine.Launched v 1113 j y) (m : i=0 ↔ j=0) (l : t≤12167) :
    run x t (-85)=run v t (-85) := by
  by_cases b : Nine.rail 1113-2≤ -85-↑t
  · rw [g.free.hears b (by decide),h.free.hears b (by decide)]
    simp only [m]
  by_cases q : t≤Nine.date 1113
  · have e := g.lower h q (-85-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=Nine.date 1113+(t-Nine.date 1113) by omega,run_add,run_add v]
  apply light_cone
  intro w _ u
  have e := g.lower h (Nat.le_refl _) (w-↑(Nine.date 1113)) (by
    unfold Nine.rail Nine.date at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem Prepared.sameTrace {r : Register} (g : Prepared x y s f) (h : Prepared v y r f)
    (m : (s.advance f).a=(r.advance f).a) (l : t≤period) :
    run x t (-948)=run v t (-948) := by
  by_cases q : t≤1103
  · exact g.earlyTrace h q
  have e : departure (f s.tally)=0 ↔ departure (f r.tally)=0 := by
    rw [departure.zero,departure.zero]
    exact iff_of_eq (congrArg (fun a : Bool => a=true) m)
  have a := lateTrace g.launch h.launch e (t:=t-1103) (by unfold period at l;omega)
  rw [view_run,view_run,←run_add,←run_add,view,view,show 1103+(t-1103)=t by omega] at a
  exact a

theorem Prepared.trace (g : Prepared x y s f) (h : Prepared v y s f) (l : t≤period) :
    run x t (-948)=run v t (-948) := g.sameTrace h rfl l

theorem Station.trace (g : Station x p k s) (h : Station v p k s) (t : Nat) :
    run x t (-948)=run v t (-948) := by
  let n := t/period
  let r := t%period
  rw [show t=period*n+r from (Nat.div_add_mod _ _).symm,run_add,run_add v]
  exact (g.each n).ready.trace (h.each n).ready (by unfold r period;omega)

end Rule30.MovingReel
