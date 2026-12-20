import Rule30.LampStopOctaveWatch

/-!
The receiver knows the last admissible arrival time and the clock
phase at its western edge. Neither the actual arrival nor the computed
bit is needed to prepare it. Any shorter route may report a hit.
-/
namespace Rule30.LampStop.Octave.Watch
open HiddenFollow.Phase
open HiddenTile
open HiddenTile.Restart (Past under)
open Grid.Revisit.PhaseCounter
open Wander (Cmd space time value code shift)
open Tally (Placed mark Section)
open Lookup (Flight pin)

def wall : Row := fun i => decide (i%2=0)
def cover (T : Nat) (v : List Cmd) :=
  under (Dock.tone (4+shift v+13)) (-519) T wall
def plate (j : Int) (T : Nat) (v : List Cmd) :=
  Tally.patch (cover T v) j 4 (code v++[.sample])
def Fits (j : Int) (T : Nat) (v : List Cmd) := j-↑(space v)-1194= -519-↑T

variable {x : Row} {d b : Bool} {j : Int} {T : Nat} {v u : List Cmd}

structure Ready (x : Row) (j : Int) (T : Nat) (v : List Cmd) (d : Bool) : Prop where
  edge : Edge x j .a (pin d)
  prep : ∀r,r<j → x r=plate j T v r
  fits : Fits j T v
  inside : 16<j

theorem Ready.cold (h : Ready x j T v d) : Placed x j 4 (code v++[.sample]) :=
  (Tally.installed _ _ _ _).congr (fun r l => (h.prep r l).symm)

theorem west (q : Fits j T v) : Past (plate j T v) (-519-4*↑T) := by
  intro i l
  have p : Past wall (-519) := fun _ _ => rfl
  have a := p.underneath (Int.le_refl _) (Dock.tone (4+shift v+13)) T
  unfold Fits at q
  rw [plate,Tally.untouched _ _ _ _ _ (.inl (by rw [(Wander.sizes v).2.2];omega))]
  exact a i l

theorem Ready.stop (h : Ready x j T v d) (e : 514+time d v=T) :
    Past (run x T) (-519) := by
  have b := h.cold
  have z := h.edge
  have r : Tap.value (Lane.a.state (pin d))=d := by cases d <;> rfl
  have t : Lane.a.offset (pin d)+mark (Lane.a.state (pin d))=514 := by cases d <;> rfl
  obtain ⟨o,q,a,_,c,_⟩ := Wander.shadow z b
  rw [r,t,e] at c
  have s := Wander.skip b
  rw [(Wander.sizes v).1,(Wander.sizes v).2.1] at s
  have g := Section.pass (a:=.sample) s.1 a rfl
  have w : mark o≤Section.sample.cost o := by cases o <;> decide
  have l := h.fits
  unfold Fits at l
  apply Dock.restore (p:=4+shift v+13) (j:=-519) (y:=wall)
  · intro i hi
    rw [h.prep _ (by omega),plate,Tally.untouched _ _ _ _ _ (.inl
      (by rw [(Wander.sizes v).2.2];omega))]
    rfl
  intro k hk
  rw [←l]
  exact g.1 k (by omega)

theorem Ready.arrive (h : Ready x j T (v++u) d) (f : Flight d v (j-161) b) :
    Path.Report x 0 (514+time d v) b ∧ Tap.Core (run x (514+time d v)) (-519) b := by
  have e := Lookup.passage (v:=v) (u:=u) (i:=0) h.edge h.cold h.inside
    (by rw [f.distance,Int.sub_zero])
  rw [f.result] at e
  exact ⟨e.1,e.2.1⟩

theorem Ready.first (h : Ready x j T (v++u) d) (f : Flight d v (j-161) true) :
    detector.fires (run x (514+time d v)) ∧ ∀t,t<514+time d v → ¬detector.fires (run x t) := by
  obtain ⟨a,b⟩ := h.arrive f
  exact ⟨accept b ((a.2.1 true).mpr rfl),fun t l g => a.1 t l true (tail g)⟩

theorem Ready.none (h : Ready x j T v d) (f : Flight d v (j-161) false)
    (e : 514+time d v=T) (t : Nat) : ¬detector.fires (run x t) := by
  obtain ⟨a,b⟩ := Ready.arrive (u:=[]) (by simpa using h : Ready x j T (v++[]) d) f
  rw [e] at a b
  rcases Nat.lt_trichotomy t T with l | rfl | l
  · exact fun g => a.1 t l true (tail g)
  · exact fun g => Bool.noConfusion ((a.2.1 true).mp (tail g))
  rw [show t=T+(t-T) by omega,run_add]
  exact quiet b (h.stop e) _ (by omega)

end Rule30.LampStop.Octave.Watch
