import Rule30.CompassBellCrestTempoFieldCarryChimeEdit

/-! A single changed raw head changes every later selector. On
the whole reporting column it switches to the other branch
with no extra transient at all. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Rule30.HiddenTile

theorem following (w : Word) (k j i : Nat) (e f : Bool) (h : k<j) (z : i<period) :
    Recur.trace (seed w) k e f (period*j+i) Oak.station≠sensor w false (period*j+i) ↔
      Recur.gap i ∧ e≠f := by
  have a := (loaded w).1.later e f h
  have b := (loaded w).1.live j
  have p := Recur.compare a.1.covered b.1.covered z
  rw [a.2,b.2] at p
  change _≠run (seed w) _ Oak.station ↔ _
  rw [Recur.same _ _ _ _ (by unfold period;omega),run_add]
  exact p.trans (and_congr_right (fun _ => by
    cases Recur.state (menu w) (seed w 0) j <;> cases e <;> cases f <;> decide))

theorem now (w : Word) (k i : Nat) (e f : Bool) (z : i<period) :
    Recur.trace (seed w) k e f (period*k+i) Oak.station≠sensor w false (period*k+i) ↔
      Recur.gap i ∧ e≠f := by
  by_cases h : i<9184
  · have p : Recur.trace (seed w) k e f (period*k+i) Oak.station=sensor w false (period*k+i) :=
      if l : i<1668 then before _ _ _ _ _ l else middle _ _ _ _ _ (by omega) h
    simp [p,show ¬Recur.gap i by unfold Recur.gap;omega]
  exact across _ _ _ _ _ (by omega) z

theorem difference (w : Word) (k t : Nat) (e f : Bool) :
    Recur.trace (seed w) k e f t Oak.station≠sensor w false t ↔
      period*k≤t ∧ Recur.gap (t%period) ∧ e≠f := by
  by_cases g : period*k≤t
  · rw [and_iff_right g]
    let j := t/period
    let i := t%period
    have p : t=period*j+i := by unfold j i period;omega
    have l : i<period := by unfold i period;omega
    have v : Recur.trace (seed w) k e f (period*j+i) Oak.station≠sensor w false (period*j+i) ↔
        Recur.gap i ∧ e≠f := by
      by_cases a : k<j
      · exact following _ _ _ _ _ _ a l
      rw [show j=k by unfold j period at *;omega]
      exact now _ _ _ _ _ l
    rwa [←p] at v
  rw [Recur.fixed _ _ (by omega)]
  exact iff_of_false (fun q => q rfl) (fun q => g q.1)

theorem adopt (w : Word) (k t : Nat) (e f : Bool) (g : period*k≤t) :
    Recur.trace (seed w) k e f t Oak.station=sensor w (e^^f) t := by
  have v := difference w k t e f
  rw [and_iff_right g,show e≠f ↔ (e^^f)=true by cases e <;> cases f <;> decide,
    ←changes] at v
  generalize Recur.trace (seed w) k e f t Oak.station=a at v ⊢
  generalize sensor w (e^^f) t=b at v ⊢
  generalize sensor w false t=c at v
  cases a <;> cases b <;> cases c <;> simp_all

theorem editClock (w : Word) (k t : Nat) (e f : Bool)
    (h : period*k≤t) (l : period*w.length≤t) :
    Recur.trace (seed w) k e f (t+447663) Oak.station=
      Recur.trace (seed w) k e f t Oak.station := by
  rw [adopt _ _ _ _ _ h,adopt _ _ _ _ _ (by omega),clock _ _ _ l]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
