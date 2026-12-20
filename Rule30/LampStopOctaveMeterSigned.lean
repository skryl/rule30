import Rule30.LampStopOctaveMeterAlarm

/-!
Negative results and missing requests. If the final count is negative,
the cap is restored at least 3060 ticks before the last marker could
arrive. The idle field stays dark at the detector until the checkerboard
has covered its western pair. No nonnegativity promise is required.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open HiddenTile.Restart (Past Bar)
open Grid.Revisit.PhaseCounter
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Wander (Cmd space shift time code)
open Tally (Placed mark)
open Ruler (frame)

variable {x : Row} {A B X : Nat} {u : List Job}

def Prepared (x : Row) (A B : Nat) (u : List Job) :=
  ∀r,r<origin A u.length → x r=plate A B u r

theorem Prepared.cold (w : Prepared x A B u) :
    Placed x (origin A u.length) 24 (code (layout B u)++[.sample]) :=
  (Tally.installed _ _ _ _).congr (fun r e => (w r e).symm)

theorem stopped {T : Nat} (p : Past (run x T) (-519))
    (c : ∀t,t<T+9 → ¬Mark (run x t) 0 false) (t : Nat) :
    ¬detector.fires (run x t) := by
  by_cases l : t<T+9
  · exact fun g => c t l (tail g)
  have q : Bar x T (-540-↑t) (-520) := fun i _ e => p _ (by omega)
  have f := (q.grow (by decide) (by omega)).move (by decide) (t-(T+9)) (-518) (by omega) (by decide)
  rw [Nat.add_sub_of_le (by omega)] at f
  intro g
  exact Bool.false_ne_true (((fires.mp g) 1 (by decide)).symm.trans f)

theorem freeze (w : Prepared x A B u)
    (b : ∀r,r<last A B u.length → Border (frame x r) (-519-↑(last A B u.length))
      (24+shift (layout B u)+13+r))
    (c : ∀t,t<last A B u.length+9 → ¬Mark (run x t) 0 false) (t : Nat) :
    ¬detector.fires (run x t) := by
  let T := last A B u.length
  have p : Past (run x T) (-519) := by
    apply Dock.restore (p:=24+shift (layout B u)+13) (j:=-519) (y:=Watch.wall) _ b
    intro i hi
    have a := alignment A B u
    rw [w _ (by omega),plate,Tally.untouched _ _ _ _ _ (.inl
      (by rw [(Wander.sizes _).2.2];omega))]
    rfl
  exact stopped p c t

theorem late (A : Nat) (u : List Job) (q : X≤B) :
    (↑(arrival A B X+500+time true (layout B u):Nat):Int)+3060*register X u=
      ↑(last A B u.length) := by
  have g := (full true B u).2.1
  unfold arrival register last date
  omega

theorem Ready.negative (h : Ready x A B X u) (l : register X u<0) (t : Nat) :
    ¬detector.fires (run x t) := by
  have a := alignment A B u
  have r := late A u h.capacity
  have w := h.cold
  have b := (Watch.clock h.launch w).2
  rw [show Tap.value .low=true by rfl,show mark .low=500 by rfl,a] at b
  apply freeze (u:=u) (A:=A) (B:=B) h.west (fun k e => b k (by omega)) _ t
  obtain ⟨o,q,_,_,f,s⟩ := Wander.shadow h.launch w
  rw [show Tap.value .low=true by rfl,show mark .low=500 by rfl] at f
  have m : mark o≤514 := by cases o <;> decide
  have y := h.delay
  intro n z hit
  have g := Tally.installed (fun _ => false) (origin A u.length) (24+n)
    (code (layout B u)++[.sample])
  apply Wander.dark (i:=0-↑n) g (by unfold origin;omega)
    (by rw [(Wander.sizes _).2.2];omega) false
  intro k b1
  have e := s (u:=n) (i:=0-↑n+↑k) g (by omega) (by unfold origin;omega) (by omega) (by omega)
  rw [←e,frame,show (0:Int)-↑n+↑k+↑n=0+↑k by omega]
  exact hit k b1

theorem Ready.test (h : Ready x A B X u) :
    detector.eventually x ↔ 0<register X u := by
  by_cases l : register X u<0
  · exact iff_of_false (fun a => h.negative l _ a.choose_spec) (by omega)
  exact h.alarm (by omega)

theorem idle (w : Prepared x A B u) (l : A≤900)
    (a : ∀t,Border (frame x t) (origin A u.length) (24+t)) (t : Nat) :
    ¬detector.fires (run x t) := by
  have h (k : Nat) := w.cold.wait (t:=k) (q:=24+k) (fun i _ => a i) rfl
  have e := alignment A B u
  apply freeze w _ _ t
  · intro k _
    have g := Wander.skip (h k)
    rw [(Wander.sizes _).1,(Wander.sizes _).2.1] at g
    rw [←e]
    exact (Tally.Section.On.west (a:=.sample) g.1).rephase (by rw [Tally.Section.advance];omega)
  intro n z g
  apply Wander.dark (i:=0-↑n) (h n) (by unfold origin;omega)
    (by rw [(Wander.sizes _).2.2];omega) false
  intro k b
  rw [frame,show (0:Int)-↑n+↑k+↑n=0+↑k by omega]
  exact g k b

end Rule30.LampStop.Octave.Meter
