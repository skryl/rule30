import Rule30.WatchHeadCanalDualRelay

/-! The calibration of a cut is a consequence of its eventual
gate. Even if an early change needs fourteen steps to settle,
the oscillator sees no transient of any kind. -/
namespace Rule30.Cable.Dual.Guard
open Rotor.Front.Pair.Compass.Queue
open Flare
open Column.Heartbeat (lost pulse)

def Silent (x : Row) (t : Nat) :=
  (¬Prefix.alarm.eventually x) ∧ (¬∃j,lost x j) ∧ ∀j,run x j 2=pulse (t+j)

variable {T t d : Nat} {x : Row} {v : Bool}

theorem Pass.ready (p : Pass T x d v) (e : t+d=T) : Armed x (Flare.site (8*t%11)) := by
  apply Oscillator.primed
  intro i hi
  have q := Back.past (Key.base p.1)
  rw [q i (by
    unfold Flare.site at hi
    unfold Key.address Oscillator.count gate
    by_cases z : t=0
    · subst t;omega
    omega)]
  exact Flare.same (by unfold Flare.site Key.address Oscillator.count gate;omega)

theorem Pass.silent (p : Pass T x d false) (e : t+d=T) : Silent x t := by
  have a := p.ready e
  have y : Key.begins x := by
    refine ⟨47+(2-Flare.site (8*t%11)),?_⟩
    intro i hi
    rw [a.1 i (by unfold Flare.site;omega)]
    exact Flare.same (by omega)
  have v : ¬rings x := by
    rw [Key.exact y p.1]
    change ¬run x d (Oscillator.pin T)=true
    rw [p.2];decide
  refine ⟨by rwa [Prefix.hears],by rwa [Column.Heartbeat.event a],?_⟩
  intro j
  have q := (Column.Heartbeat.rhythm a v).2.1 j
  rw [q,pulse,pulse,show (j+7*(8*t%11))%11=(t+j)%11 by omega]

end Rule30.Cable.Dual.Guard
