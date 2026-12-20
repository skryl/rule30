import Rule30.LampStopOctaveMeterRoute
import Rule30.LampStopOctaveWatchPending

/-!
A fixed alarm tests the final register for positivity. Its left cap
depends only on capacity, initial clock and command count. A register
returning to zero can have had arbitrarily many earlier high states.
-/
namespace Rule30.LampStop.Octave.Meter
open HiddenFollow.Phase
open HiddenTile.Restart (Past under)
open Grid.Revisit.PhaseCounter
open Wander (Cmd space shift time value code)
open Tally (Placed)
open Ruler (frame)

def back (A B : Nat) (u : List Job) :=
  under (Dock.tone (24+shift (layout B u)+13)) (-519) (last A B u.length) Watch.wall
def plate (A B : Nat) (u : List Job) :=
  Tally.patch (back A B u) (origin A u.length) 24 (code (layout B u)++[.sample])

structure Ready (x : Row) (A B X : Nat) (u : List Job) : Prop where
  launch : Bridge.Arrival x (origin A u.length) 24 .low (arrival A B X)
  west : ∀r,r<origin A u.length → x r=plate A B u r
  capacity : X≤B
  delay : A≤900

variable {x : Row} {A B X t : Nat} {u : List Job} {v : List Cmd} {b : Bool}

theorem Ready.cold (h : Ready x A B X u) :
    Placed x (origin A u.length) 24 (code (layout B u)++[.sample]) :=
  (Tally.installed _ _ _ _).congr (fun r e => (h.west r e).symm)

theorem Ready.past (h : Ready x A B X u) : Past x (-519-4*↑(last A B u.length)) := by
  intro r l
  have e := alignment A B u
  have p : Past Watch.wall (-519) := fun _ _ => rfl
  have a := p.underneath (Int.le_refl _) (Dock.tone (24+shift (layout B u)+13)) (last A B u.length)
  rw [h.west _ (by omega),plate,Tally.untouched _ _ _ _ _ (.inl
    (by rw [(Wander.sizes _).2.2];omega))]
  exact a _ l

theorem Ready.report (h : Ready x A B X u) (l : ∃w, layout B u=v++w)
    (e : arrival A B X+500+time true v=t) (s : origin A u.length-↑(space v)-675+↑t=0)
    (f : value true v=b) :
    Path.Report x 0 t b ∧ Tap.Core (run x t) (-519) b := by
  obtain ⟨w,k⟩ := l
  have a := h.cold
  rw [k] at a
  have g := Wander.enter a h.launch
  rw [show Tap.value .low=true by rfl,show Tally.mark .low=500 by rfl] at g
  have y := g.go (u:=v)
  rw [←Ruler.add,e,f] at y
  have z := y.physical
  rw [show origin A u.length-1194-↑(space v)+↑t= -519 by omega] at z
  have r := h.delay
  rw [←f] at z ⊢
  exact ⟨Wander.station h.launch (Watch.trim (u:=v) (v:=w) a) e s (by unfold origin;omega),z.1⟩

theorem Ready.nonzero (h : Ready x A B X u) (e : 0<register X u) :
    first x (stamp A B u.length (register X u)) := by
  obtain ⟨a,b,c⟩ := run_path A B X u h.capacity e
  obtain ⟨m,r⟩ := h.report (take B u _ e) a b c
  exact found m r

theorem Ready.zero (h : Ready x A B X u) (e : register X u=0) (t : Nat) :
    ¬detector.fires (run x t) := by
  have l := finish A B X u h.capacity e
  have s := alignment A B u
  obtain ⟨m,r⟩ := h.report (v:=layout B u) ⟨[],by rw [List.append_nil]⟩ l
    (by omega) (full true B u).2.2
  apply no_hit m r _ t
  have p := (Watch.clock h.launch h.cold).2
  rw [show Tap.value .low=true by rfl,show Tally.mark .low=500 by rfl,l,s] at p
  apply Dock.restore (p:=24+shift (layout B u)+13) (j:=-519) (y:=Watch.wall) _ p
  intro i hi
  rw [h.west _ (by omega),plate,Tally.untouched _ _ _ _ _ (.inl
    (by rw [(Wander.sizes _).2.2];omega))]
  rfl

theorem Ready.alarm (h : Ready x A B X u) (e : 0≤register X u) :
    detector.eventually x ↔ 0<register X u := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro l
    exact h.zero (by omega) _ g
  exact fun a => ⟨_,(h.nonzero a).1⟩

end Rule30.LampStop.Octave.Meter
