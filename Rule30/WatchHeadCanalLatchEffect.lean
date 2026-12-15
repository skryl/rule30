import Rule30.WatchHeadCanalLatchCode

/-! Each single edit, and also both edits together. On an
earlier mark the later true echo is physically ignored. On the
negative inputs even both edits together leave the clock intact. -/
namespace Rule30.Cable.Latch
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Flare.Column.Heartbeat (pulse lost)
set_option maxRecDepth 4500

variable {x : Row} {t d u : Nat} {v : Bool}

theorem reportsPass (h : Dual.Guard.Pass t x d v) (l : d≤t) :
    (Flare.Prefix.alarm.eventually x ↔ v=true) ∧ ((∃j,lost x j) ↔ v=true) := by
  have a := h.ready (t:=t-d) (by omega)
  have g : Flare.Key.begins x := by
    refine ⟨47+(2-Flare.site (8*(t-d)%11)),?_⟩
    intro i hi
    rw [a.1 i (by unfold Flare.site;omega)]
    exact Flare.same (by omega)
  rw [Flare.Prefix.hears,Flare.Column.Heartbeat.event a,Flare.Key.exact g h.1]
  change (run x d (Oscillator.pin t)=true ↔ _) ∧ (run x d (Oscillator.pin t)=true ↔ _)
  rw [h.2];simp

variable (n : Nat) (a b : Bool)

theorem twoEdits (e f : Bool) :
    let y := stage n a b e f
    (Flare.Prefix.alarm.eventually y ↔ answer a b e f=true) ∧
    ((∃j,lost y j) ↔ answer a b e f=true) :=
  reportsPass (leg n a b e f) (by unfold T;omega)

theorem noFalse (e f : Bool) :
    Dual.Guard.Silent (stage n a false e f) (epoch n+4) :=
  (leg n a false e f).silent (by unfold T;omega)

theorem Link.actual (q : Link) : q.clock.x=q.x := rfl

theorem actualRow : (clock n a b).x=start n a b := by
  rw [clock,Link.actual]
  simp only [link]

def interrupt (s : Bool) := Fork.cut (clock n a b) 10 (date n s)

theorem interrupted (s : Bool) : interrupt n a b s=
    Tower.Sentry.flip (run (start n a b) (date n s)) (spot n s) := by
  rw [interrupt,Fork.cut,selected,spot,actualRow]

theorem single (s : Bool) (i : Int) :
    interrupt n a b s i≠run (start n a b) (date n s) i ↔ i=spot n s := by
  by_cases h : i=spot n s <;> simp [interrupted,Tower.Sentry.flip,Tower.trial,h]

theorem firstCut : Dual.Guard.Pass (T n) (interrupt n a b true) 12 false := by
  have q := leg n a b true false
  rw [show answer a b true false=false by cases a <;> cases b <;> decide] at q
  rw [interrupted,early,earlyPlace]
  unfold Dual.Guard.Pass
  rw [show 12=4+8 from rfl,run_add]
  exact q

theorem secondCut : Dual.Guard.Pass (T n) (interrupt n a b false) 8 (a && b) := by
  have q := leg n a b false true
  rw [show answer a b false true=(a && b) by cases a <;> cases b <;> decide] at q
  rw [interrupted,late,latePlace,run_add]
  exact q

theorem silent : Dual.Guard.Silent (interrupt n a true a) (date n a) := by
  cases a
  · exact (secondCut n false true).silent (by rw [late,T])
  exact (firstCut n true true).silent rfl

theorem echo :
    run (start n true true) (date n false) (spot n false)=true ∧
    Flare.Prefix.alarm.eventually (interrupt n true true false) ∧
    ¬(clock n true true).Mark (program n).size 3 ((clock n true true).row (age n false)) := by
  refine ⟨(pulses n true true).2,?_,?_⟩
  · exact (reportsPass (secondCut n true true) (by unfold T;omega)).1.mpr rfl
  exact fun e => Bool.false_ne_true ((qualified n true true false).mp e).1.symm

theorem decoy :
    run (start n true false) (date n false) (spot n false)=true ∧
    Dual.Guard.Silent (start n true false) 0 :=
  ⟨(pulses n true false).2,(gated n true false).silent (by omega)⟩

end Rule30.Cable.Latch
