import Rule30.PentaTollSwiftGate
import Rule30.PentaTollSwiftDensity
import Rule30.PentaTollSwiftPulse
import Rule30.PentaTollSwiftLineMask

/-! The same fixed gated installation admits the fixed-offset law.
The physical task remaining is to realize the Eastern samples at
eligible slots with a finite input and a fixed periodic continuation. -/
namespace Rule30.Penta.Toll.Swift.Nine.Gate
open Eye (Changing)
set_option Elab.async false
variable {p : Two.CM.Table} {σ : Two.CM.State} {x : Row}

theorem pressure (e : Fits x cards) (g : Returns p σ x) :
    Changing x (-1) ∧ Changing x 4 ∧ Changing x 220 ∧
    (∀i : Int,-1≤i → Changing x i ∨ Changing x (i+1)) :=
  pressureFor (unit (Triad.instanceFor p σ)) e periodic (ordered p σ x e g)
    ((route p σ x e g).gaps (Eye.begins _) (admittedHigh e))

def LineReturns (p : Two.CM.Table) (σ : Two.CM.State) (x : Row) :=
  fixed.LineTests (Triad.beginAt (Triad.instanceFor p σ)) (pickup x) (voice x)

theorem line (e : Fits x cards) (g : LineReturns p σ x) :
    fixed.Line (Triad.beginAt (Triad.instanceFor p σ)) (receive cards x) (voice x) := by
  have h := admittedHigh e
  rw [reads] at h ⊢
  exact Code.LineTests.route g h

theorem lineOrder (e : Fits x cards) (g : LineReturns p σ x) :
    ((unit (Triad.instanceFor p σ)).flow x).Ordered := by
  intro k
  exact ⟨_,(line e g).fifo (admittedHigh e) k⟩

theorem linePressure (e : Fits x cards) (g : LineReturns p σ x) :
    Changing x (-1) ∧ Changing x 4 ∧ Changing x 220 ∧
    (∀i : Int,-1≤i → Changing x i ∨ Changing x (i+1)) :=
  pressureFor (unit (Triad.instanceFor p σ)) e periodic (lineOrder e g)
    ((line e g).gaps (admittedHigh e))

theorem thin (e : Fits x cards) (g : Returns p σ x) :
    fixed.Thin (receive cards x) (voice x) :=
  (route p σ x e g).thin (Eye.begins _) (admittedHigh e)

theorem lineThin (e : Fits x cards) (g : LineReturns p σ x) :
    fixed.Thin (receive cards x) (voice x) := (line e g).thin (admittedHigh e)

theorem configured (p : Two.CM.Table) (σ : Two.CM.State) (e : Fits x cards) :
    Fits x (unit (Triad.instanceFor p σ)).program := e

theorem lineLoad (e : Fits x cards) (g : LineReturns Eye.growing (Eye.stage 0) x) :
    ((unit (Triad.instanceFor Eye.growing (Eye.stage 0))).flow x).Unbounded := by
  let u := unit (Triad.instanceFor Eye.growing (Eye.stage 0))
  exact u.growth (Station.machine Eye.growing (Eye.stage 0)) rfl rfl
    (configured Eye.growing (Eye.stage 0) e) (lineOrder e g) Eye.interpreterGrows

theorem memory (e : Fits x cards) (g : Returns p σ x) : Remote x cards fixed.period := by
  have o := ordered p σ x e g
  let u := unit (Triad.instanceFor p σ)
  apply remote periodic e (o.late (u.consistent e))
  intro t d
  obtain ⟨j,l,a,_⟩ := (route p σ x e g).gaps (Eye.begins _) (admittedHigh e) t d
  exact ⟨j,l,a⟩

theorem lineMemory (e : Fits x cards) (g : LineReturns p σ x) : Remote x cards fixed.period := by
  have o := lineOrder e g
  let u := unit (Triad.instanceFor p σ)
  apply remote periodic e (o.late (u.consistent e))
  intro t d
  obtain ⟨j,l,a,_⟩ := (line e g).gaps (admittedHigh e) t d
  exact ⟨j,l,a⟩

theorem lineStorage (e : Fits x cards) (g : LineReturns p σ x) :
    Idle.Standby x cards fixed.period ∧ Idle.Delays x cards fixed.period := by
  let u := unit (Triad.instanceFor p σ)
  have live := (lineOrder e g).late (u.consistent e)
  have gaps (t n : Nat) : ∃j,t≤j ∧ ∀i,i<n → receive cards x (j+i)=false := by
    obtain ⟨j,l,a,_⟩ := (line e g).gaps (admittedHigh e) t n
    exact ⟨j,l,a⟩
  exact ⟨Idle.standby periodic e live gaps,Idle.delays periodic e live gaps⟩

theorem format (p : Two.CM.Table) (σ : Two.CM.State) :
    Format fixed (unit (Triad.instanceFor p σ)) := ⟨periodic,rfl,rfl⟩

theorem lineSimulation (e : Fits x cards) (g : LineReturns p σ x) :
    (simulation fixed (unit (Triad.instanceFor p σ))).Rel (Triad.instanceFor p σ) x :=
  (format p σ).launch e (line e g)

theorem lineUpdates (e : Fits x cards) (g : LineReturns p σ x) (m : Nat) :
    let s := Triad.instanceFor p σ
    ∃j,m+fixed.period*(Triad.beginAt s).length≤j ∧
      Loaded fixed (unit s) (iterateSource (Two.step (unit s).p) s m)
        (scene x j) (fixed.period+8*j) :=
  (format p σ).returns e (line e g) m

theorem lineTimers (e : Fits x cards) (g : LineReturns p σ x) :
    Idle.Timers cards fixed.period ∧ Idle.Silent cards fixed.period := by
  let u := unit (Triad.instanceFor p σ)
  exact Idle.tests periodic e ((lineOrder e g).late (u.consistent e))
    ((format p σ).dense e (line e g))

theorem linePulses (e : Fits x cards) (g : LineReturns p σ x) :
    Idle.Pulses cards fixed.period := (lineTimers e g).2.pulses periodic

theorem lineStationary (p : Two.CM.Table) (σ : Two.CM.State)
    (east : Period) (w : List Bool) (g : LineReturns p σ ((stock east).row w)) :
    let y := (stock east).row w
    (∀t,sparse (run y) t ↔ plate.fires (run y t)) ∧
    (plate.eventually y ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run y) t) ↔ Two.CM.Terminates p σ) := by
  let u := unit (Triad.instanceFor p σ)
  have e : Fits ((stock east).row w) cards := periodic.ready east w
  have o := lineOrder e g
  exact ⟨fun t => (e.every t).1,(u.alarm e o).trans (Triad.universal p σ),
    (u.repeated e o).trans (Triad.universal p σ)⟩

end Rule30.Penta.Toll.Swift.Nine.Gate
