import Rule30.MovingReelYard

/-! The stationary column is independent of all packet states
throughout an arbitrary trip, except for one possible defect. -/
namespace Rule30.MovingReel
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Fir (view view_run)
open Ruler (frame)

def reachSpan (p : List Bool) := CyclicScan.Shuttle.span (radius p)

variable {x y v z : Row} {i j : Holly.Phase} {t : Nat} {p : List Bool} {s r : Register}
    {f : CyclicScan.Twin.Update}

theorem Arch.flying (h : Arch x y f p s) :
    Nine.Flight false (CyclicScan.Twin.after x 216 (-109)) (reachSpan p)
      (departure (f s.tally)) (settle.load (railTape p y)) := ⟨by unfold reachSpan CyclicScan.Shuttle.span radius;omega,h.send⟩

theorem Arch.launch (h : Arch x y f p s) :
    Nine.Launched (view (run x 1103) (-863)) (reachSpan p) (departure (f s.tally))
      (Holly.batch (Nine.landing false) (settle.load (railTape p y))) := by
  have a := h.flying.launching
  rw [Nine.start,CyclicScan.Twin.after,show ForwardLoom.Braid.view=view by rfl,view_run,←run_add] at a
  have e : view (view (run x 1103) (-109)) (-754)=view (run x 1103) (-863) := by
    funext i
    rw [view,view,view]
    congr 1
    omega
  rw [show 216+887=1103 by rfl,e] at a
  exact a

theorem Arch.earlyTrace {r : Register} (g : Arch x y f p s) (h : Arch v y f p r) (l : t≤1103) :
    run x t (-948)=run v t (-948) := by
  by_cases b : t<463
  · apply light_cone
    intro i _ u
    rw [g.base _ (by omega),h.base _ (by omega)]
  have a := (Nine.sent (y:=cold (Nine.arm (reachSpan p)
    (Holly.batch (Nine.landing false) (settle.load (railTape p y))))) g.flying.2).base
  have d := (Nine.sent (y:=cold (Nine.arm (reachSpan p)
    (Holly.batch (Nine.landing false) (settle.load (railTape p y))))) h.flying.2).base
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

theorem Arch.hears (h : Arch x y f p s) (u : Nat) (l : u≤10526+54*p.length) :
    run x (1103+u) (-948)=Nine.beat (departure (f s.tally)) u := by
  have a := h.launch.free.hears (j:=-85) (t:=u) (by unfold Nine.rail reachSpan CyclicScan.Shuttle.span radius;omega) (by decide)
  rw [view_run,←run_add,view] at a
  simpa only [Nine.beat,true_and] using a

theorem Arch.high (g : Arch x z f p s) :
    run x 1589 (-948)=(!(s.advance f).a) := by
  rw [show 1589=1103+486 by decide,g.hears _ (by omega),Nine.beat]
  by_cases a : departure (f s.tally)=0
  · rw [if_pos ⟨a,rfl⟩,show (s.advance f).a=true from (departure.zero _).mp a];rfl
  have b : (s.advance f).a=false := Bool.eq_false_iff.mpr (fun h => a ((departure.zero _).mpr h))
  rw [if_neg (by simp [a]),b]
  decide

theorem afterArchPulse (g : Nine.Launched x (reachSpan p) i z) (h : Nine.Launched y (reachSpan p) j z)
    (l : 10526+54*p.length<t) (u : t≤12167+60*p.length) :
    run x t (-85)=run y t (-85) := by
  by_cases q : t≤Nine.date (reachSpan p)
  · have e := g.lower h q (-85-↑t) (by unfold Nine.rail reachSpan CyclicScan.Shuttle.span radius;omega)
    rwa [frame,frame,Int.sub_add_cancel] at e
  rw [show t=Nine.date (reachSpan p)+(t-Nine.date (reachSpan p)) by omega,run_add,run_add y]
  apply light_cone
  intro w _ v
  have e := g.lower h (Nat.le_refl _) (w-↑(Nine.date (reachSpan p))) (by
    unfold Nine.rail Nine.date reachSpan CyclicScan.Shuttle.span radius at *;omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem Arch.isolated (g : Arch x z f p s) (h : Arch y z f p r) (l : t<duration p) :
    run x t (-948)≠run y t (-948) ↔ t=1589 ∧ (s.advance f).a≠(r.advance f).a := by
  by_cases e : t=1589
  · subst t
    simp [g.high,h.high]
  simp only [e,false_and,iff_false]
  intro v
  apply v
  by_cases w : farTime p≤t
  · rw [show t=farTime p+(t-farTime p) by omega,run_add,run_add y]
    exact g.out.quiet h.out (by unfold farTime duration at *;omega)
  by_cases q : t≤1103
  · exact g.earlyTrace h q
  by_cases b : t-1103≤10526+54*p.length
  · rw [show t=1103+(t-1103) by omega,g.hears _ b,h.hears _ b,Nine.beat,Nine.beat,
      if_neg (by omega),if_neg (by omega)]
  have a := afterArchPulse g.launch h.launch (t:=t-1103) (by omega) (by unfold farTime duration period at *;omega)
  rw [view_run,view_run,←run_add,←run_add,view,view,show 1103+(t-1103)=t by omega] at a
  exact a


end Rule30.MovingReel
