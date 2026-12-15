import Rule30.CompassQueueFlarePortSwitch

/-! The first accepted contact determines the alarm time. The
qualified contact also decides marked halting on the Switch input
families. Input contacts alone decide neither. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Pulse (Word)
open Relay (tape)
open CTS (next)

def accepted (x : Row) := ∃ t,pulse (run x t) (site 0)
def supported (w : Word) := w.length≤1 ∨ ∃ m b,w=tape m b

theorem report (w : Word) :
    Prefix.alarm.eventually (Switch.code.row w) ↔ accepted (Switch.code.row w) := by
  rw [Prefix.hears]
  exact (connected w).alarm

theorem marked (w : Word) (h : supported w) :
    Halts next Switch.target.marked (Switch.start w) ↔ accepted (Switch.code.row w) := by
  rw [←report]
  rcases h with h|⟨m,b,rfl⟩
  · exact Switch.smallCase w h
  exact Switch.localized ..

theorem blocked (m u : Nat) (b : Bool) (l : u≤Switch.depth m+6)
    (v : u%11=5 ∨ u%11=8) :
    raw (run (Switch.code.row (tape m b)) u) (site 0) ∧
      ¬phase (run (Switch.code.row (tape m b)) u) (site 0) := by
  apply contacts _ _ v
  left
  rw [opensAfter,Relay.length,Nat.add_sub_cancel]
  have e := (Switch.long m).1
  unfold Switch.depth at *
  omega

theorem arbitrarilyMany (k : Nat) :
    let m := 4*k
    let t := Switch.depth m
    let p := tape m true
    let q := tape m false
    let x := Switch.code.row p
    let y := Switch.code.row q
    (∀ b i,i<k → Switch.WritesPair (Switch.atStep (tape m b) (3*i+2))) ∧
    (∀ i<k,∀ b, let z := run (Switch.code.row (tape m b)) (11*i+5)
      raw z (site 0) ∧ ¬phase z (site 0)) ∧
    (Switch.large m true).Mark 3 1 ((Switch.large m true).row 3) ∧
    firstPulse x (site 0) (394+209*t) ∧ first x (425+209*t) ∧
    (∀ i,Switch.WritesPair (Switch.state m (3*i+2)) ∧
      ∃ n≥3*i+2, Switch.readyAt m (3*i+2) n) ∧
    (∀ i,raw (run y (11*i+5)) (site 0)) ∧
    ¬accepted y ∧ ¬rings y := by
  refine ⟨fun b i hi => Switch.writes _ b i (by omega),
    fun i hi b => blocked _ _ b (by unfold Switch.depth Relay.depth;omega) (by omega),
    (Switch.promoted _).2.1,long _,Switch.sent _,
    fun i => ⟨Switch.forever _ i,Switch.recurring _ _⟩,
    fun i => (live _ _).2 (by omega),?_,Switch.quiet _⟩
  rintro ⟨u,e⟩
  exact (live _ u).1 e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
