import Rule30.DoubleRelayBobbinTrackPulsePortClock

/-! A detector looking only at site two. It learns the next gap six
ticks after a beat starts, at least two ticks before the next one. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse
set_option Elab.async false

def slow (x : Row) := run x 3 2 && !run x 6 2

variable {x : Row}

theorem grant (h : beat x) : mark (step x) ↔ run x 3 2=true :=
  ⟨fun u => u.2.2,fun v => ⟨h.2.1,h.2.2,v⟩⟩

theorem speed (h : beat x) (w : Ready (step x)) :
    event (packet (step x))=slow x := by
  unfold slow
  cases e : run x 3 2 with
  | false =>
    simp only [Bool.false_and]
    apply decide_eq_false
    intro u
    have m : mark (step x) :=
      (marked (w.through 0 (by decide)) (by decide)).mpr ⟨rfl,Or.inr u⟩
    have a := (grant h).mp m
    rw [e] at a
    contradiction
  | true =>
    have d := (grant h).mpr e
    have a := load w ((marked (w.through 0 (by decide)) (by decide)).mp d).2
    have q : run x 6 2=(!event (packet (step x))) := a.echo
    rw [q,Bool.not_not,Bool.true_and]

theorem next (h : Ready x) {t : Nat} (u : beat (run x t)) :
    First (run x (t+1)) (if slow (run x t) then 15 else 7) := by
  have a := align h u
  have p := speed u a
  have f := renewal a
  change event (packet (run x (t+1)))=_ at p
  rw [p] at f
  exact f

theorem predicts (h : Ready x) {t : Nat} (u : beat (run x t)) :
    let d := if slow (run x t) then 16 else 8
    beat (run x (t+d)) ∧ ∀j,t<j → j<t+d → ¬beat (run x j) := by
  intro d
  obtain ⟨a,b⟩ := next h u
  have c : t+d=t+1+(if slow (run x t) then 15 else 7) := by
    unfold d
    split <;> omega
  rw [c,run_add x (t+1)]
  refine ⟨a,?_⟩
  intro j l r
  have f := b (j-(t+1)) (by omega)
  rw [←run_add,show t+1+(j-(t+1))=j by omega] at f
  exact f

theorem controls (h : Ready x) {t : Nat} (u : beat (run x t))
    (a : run x (t+3) 2=true) (c : Bool) :
    First (set (run x (t+4)) c) (if c then 12 else 4) := by
  have e : run (run x t) 3 2=true := by rw [←run_add]; exact a
  have q : mark (run x (t+1)) := (grant u).mpr e
  exact ((offer h q).replace c).clock

end Rule30.DoubleRelay.Bobbin.Track.PulsePort
