import Rule30.LampStopOctaveMeterPending

/-!
Reusable all-time receiver for arbitrary command tapes with a
period-34 launch. The west preparation uses only the tape and cutoff.
Any prefix ending at the detector can signal. A late, absent or
opposite final mark has a separate permanent exclusion proof.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open HiddenTile.Restart (Past under)
open Grid.Revisit.PhaseCounter
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Wander (Cmd space shift time value code)
open Tally (Placed mark)
open Ruler (frame)

def terminal (j : Int) (T : Nat) (v : List Cmd) (P : Nat := 24) :=
  Tally.patch (under (Dock.tone (P+shift v+13)) (-519) T Watch.wall)
    j P (code v++[.sample])

structure Receiver (x : Row) (j : Int) (T : Nat) (v : List Cmd) (P : Nat := 24) : Prop where
  prep : ∀r,r<j → x r=terminal j T v P r
  fit : j-↑(space v)-1194= -519-↑T
  east : 16<j

namespace Receiver
variable {x : Row} {j i : Int} {o : State} {t T k P : Nat} {v p r : List Cmd} {d : Bool}

theorem cold (h : Receiver x j T v P) : Placed x j P (code v++[.sample]) :=
  (Tally.installed _ _ _ _).congr (fun r e => (h.prep r e).symm)

theorem cover (h : Receiver x j T v P) (i : Int) (l : i< -519-↑T) :
    x i=under (Dock.tone (P+shift v+13)) (-519) T Watch.wall i := by
  have a := h.fit
  rw [h.prep _ (by omega),terminal,Tally.untouched _ _ _ _ _ (.inl
    (by rw [(Wander.sizes _).2.2];omega))]

theorem exterior (h : Receiver x j T v P) : Past x (-519-4*↑T) := by
  intro r l
  have p : Past Watch.wall (-519) := fun _ _ => rfl
  have a := p.underneath (Int.le_refl _) (Dock.tone (P+shift v+13)) T
  rw [h.cover _ (by omega)]
  exact a _ l

theorem cap (h : Receiver x j T v P)
    (b : ∀r,r<T → Border (frame x r) (-519-↑T) (P+shift v+13+r)) : Past (run x T) (-519) :=
  Dock.restore (p:=P+shift v+13) (j:=-519) (y:=Watch.wall) h.cover b

theorem quiet (h : Receiver x j T v P)
    (a : ∀t,Border (frame x t) j (P+t)) (t : Nat) : ¬detector.fires (run x t) := by
  have w (k : Nat) := h.cold.wait (t:=k) (q:=P+k) (fun i _ => a i) rfl
  have e := h.fit
  have u := h.east
  apply stopped (h.cap _) _ t
  · intro k _
    have g := Wander.skip (w k)
    rw [(Wander.sizes _).1,(Wander.sizes _).2.1] at g
    rw [←e]
    exact (Tally.Section.On.west (a:=.sample) g.1).rephase (by rw [Tally.Section.advance];omega)
  intro n z g
  apply Wander.dark (i:=0-↑n) (w n) (by omega) (by rw [(Wander.sizes _).2.2];omega) false
  intro k b
  rw [frame,show (0:Int)-↑n+↑k+↑n=0+↑k by omega]
  exact g k b

theorem live (h : Receiver x j T v P) (a : Bridge.Arrival x j P o t)
    (e : v=p++r) (l : t+mark o+time (Tap.value o) p=k) (s : j-↑(space p)-675+↑k=i) :
    Wander.Live (run x k) (i-519) (value (Tap.value o) p) r := by
  have w := h.cold
  rw [e] at w
  have z := Wander.enter w a
  have y := z.go (u:=p)
  rw [←Ruler.add,l] at y
  have f := y.physical
  rwa [show j-1194-↑(space p)+↑k=i-519 by omega] at f

theorem report (h : Receiver x j T v P) (a : Bridge.Arrival x j P o t)
    (e : v=p++r) (l : t+mark o+time (Tap.value o) p=k) (s : j-↑(space p)-675+↑k=i)
    (f : value (Tap.value o) p=d) (m : i+16<j) : Path.Report x i k d := by
  have w := h.cold
  rw [e] at w
  rw [←f]
  exact Wander.station a (Watch.trim (u:=p) (v:=r) w) l s m

theorem hit (h : Receiver x j T v P) (a : Bridge.Arrival x j P o t)
    (e : ∃r,v=p++r) (l : t+mark o+time (Tap.value o) p=k) (s : j-↑(space p)-675+↑k=0)
    (f : value (Tap.value o) p=false) : first x k := by
  obtain ⟨r,y⟩ := e
  have u := h.live a y l s
  rw [f] at u
  exact found (h.report a y l s f h.east) u.1

theorem reject (h : Receiver x j T v P) (a : Bridge.Arrival x j P o t)
    (e : T=t+mark o+time (Tap.value o) v ∨ T+3060≤t+mark o+time (Tap.value o) v) (f : value (Tap.value o) v=true)
    (n : Nat) : ¬detector.fires (run x n) := by
  have r := h.fit
  have s := h.east
  have b := (Watch.clock a h.cold).2
  rw [r] at b
  have cap1 := h.cap (fun k l => b k (by omega))
  rcases e with l | l
  · have y : v=v++[] := (List.append_nil _).symm
    have q : j-↑(space v)-675+↑T=0 := by omega
    have u := h.live a y l.symm q
    rw [f] at u
    exact no_hit (h.report a y l.symm q f s) u.1 cap1 n
  apply stopped cap1 _ n
  obtain ⟨o,q,_,_,g,z⟩ := Wander.shadow a h.cold
  have m : mark o≤514 := by cases o <;> decide
  intro k w bad
  have y := Tally.installed (fun _ => false) j (P+k) (code v++[.sample])
  apply Wander.dark (i:=0-↑k) y (by omega) (by rw [(Wander.sizes _).2.2];omega) false
  intro b1 b2
  have u := z (u:=k) (i:=0-↑k+↑b1) y (by omega) (by omega) (by omega) (by omega)
  rw [←u,frame,show (0:Int)-↑k+↑b1+↑k=0+↑b1 by omega]
  exact bad b1 b2

theorem waiting (h : Receiver x j T v P) (a : Bridge.Arrival x j P o t)
    (e : v=p++r) (l : t+mark o+time (Tap.value o) p=k) (s : j-↑(space p)-675+↑k=i)
    (m : 535<i) (n : k≤T) :
    Watch.Pending (run x k) i (T-k) r (value (Tap.value o) p) := by
  have g := h.fit
  obtain ⟨y,q,_,u,_⟩ := Wander.algebra (Tap.value o) p r
  have w := h.cold
  rw [e] at w
  have f := (Watch.clock a (Watch.trim (u:=p) (v:=r) w)).1
  have b := (Watch.clock a h.cold).2
  rw [g] at b
  have c : (P+shift v+13+k)%34=(531+shift r)%34 := by rw [e,q];omega
  refine ⟨h.live a e l s,?_,?_,m⟩
  · rw [e,y] at g
    omega
  apply Dock.restore (p:=P+shift v+13)
  · intro z f1
    rw [h.cover _ (by omega),show T=k+(T-k) by omega,Watch.split_cover _ _ _ _ c,
      Nat.add_sub_cancel_left]
  intro z f1
  rw [show (-519:Int)-↑(T-k:Nat)-↑k= -519-↑T by omega]
  apply b
  rw [e,u]
  omega

end Receiver
end Rule30.LampStop.Octave.Meter
