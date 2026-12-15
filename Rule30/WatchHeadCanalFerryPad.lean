import Rule30.WatchHeadCanalFerryInfinite

/-! Add an arbitrary straight section to the end of a relay chain.
The physical result is an entry port with a free eastern suffix
and no assumption about the data bit it will receive. -/
namespace Rule30.Cable.Ferry
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Quick.Seven.Library.Steer.Back (repair restore)
open Dual.Guard (Pass)
set_option maxRecDepth 4500

def target (t r : Nat) := Oscillator.pin t+↑r
def port (t k r : Nat) := target t r+3*↑k+4
def track (t r : Nat) := Flare.Key.load (fun _ => false) r (Oscillator.count t) true
def goal (t k r : Nat) : Row :=
  fun i => if i<target t r then track t r i else run (medium (port t k r)) (duration k) i
def pad (t k r : Nat) :=
  repair (medium (port t k r)) (duration k) (target t r-1) (goal t k r)

variable {t k r : Nat} {x z : Row}

theorem clear (t r : Nat) : Sluice.Clear (track t r) (target t r) r := by
  intro i l _
  exact Flare.Key.saved (fun _ => false) r (Oscillator.count t) true 0 i
    (by change Oscillator.pin t-↑r+↑(0:Nat)≤i;unfold target at l;omega)

theorem released (h : Below x (track t r) (target t r)) :
    Pass t x r (x (target t r)) := by
  have f := Sluice.ordinary x (target t r) r
  constructor
  · apply Flare.Key.preserved (Flare.Key.opens (fun _ => false) r (Oscillator.count t) true)
    intro i l
    change i<Oscillator.pin t at l
    exact f.west (x:=track t r) h r (by omega) i (by unfold target;omega)
  have q := f.transmit (x:=track t r) h (clear t r)
  rw [show target t r-↑r=Oscillator.pin t by unfold target;omega] at q
  exact q

theorem formed (t k r : Nat) :
    run (pad t k r) (duration k)=goal t k r ∧
    ∀u≤duration k,∀i>target t r-1-↑(duration k)+↑u,
      run (pad t k r) u i=run (medium (port t k r)) u i := by
  apply restore
  intro i l
  exact if_neg (by omega)

theorem ready (t k r : Nat) : Ready (pad t k r) (port t k r) k := by
  intro i l _
  exact (formed t k r).2 0 (Nat.zero_le _) i (by unfold port at l;unfold duration;omega)

theorem Transit.pass (h : Below x (pad t k r) (port t k r))
    (q : Transit x (port t k r) k z) :
    Pass t z (4+r) (x (port t k r)) := by
  obtain ⟨u,v⟩ := q.exit (ready t k r) h
  rw [show port t k r-3*↑k-4=target t r by unfold port;omega,(formed ..).1] at u
  rw [show port t k r-3*↑k-4=target t r by unfold port;omega] at v
  have a := released (t:=t) (r:=r) (x:=run z 4)
    (fun i l => (u i l).trans (by rw [goal,if_pos l]))
  rw [v] at a
  unfold Pass
  rw [run_add]
  exact a

theorem pass (h : Below x (pad t k r) (port t k r)) :
    Pass t x (duration k+r) (x (port t k r)) := by
  have q := (natural x (port t k r) k).pass h
  unfold Pass duration
  rw [Nat.add_assoc,run_add]
  exact q

end Rule30.Cable.Ferry
