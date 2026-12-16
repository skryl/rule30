import Rule30.TrackChimePulsePair

/-! The observer does not compute a tap index or its absolute location.
Two vertical probes start at a fixed offset from their own epoch.
Whichever probe first loses a beat, measured from its own start, names
the data. On each probe we can stop after 2q comparisons. -/
namespace Rule30.TrackChime.Pulse.Pair
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1500000

def probe (x : Row) (t u : Nat) := broken x (t+73400320+u) (station t)
def wait (x : Row) (t q : Nat) := Odometer.first (probe x t) (2*q)
def wins (p r : Nat → Bool) (q : Nat) :=
  decide (Odometer.first p (2*q)<Odometer.first r (2*q))
def race (x : Row) (t q : Nat) := wins (probe x t) (probe x (other t q)) q

def Prompt (p : Nat → Bool) (n : Nat) (b : Bool) :=
  (∀u,u<n → p u=false) ∧ p n=b

variable {p r : Nat → Bool} {n q : Nat} {b : Bool} {x : Row} {t u : Nat} {j : Int}

theorem verdict (a : Prompt p n b) (l : n<2*q) :
    n≤Odometer.first p (2*q) ∧ (Odometer.first p (2*q)=n ↔ b=true) := by
  obtain ⟨_,e,v⟩ := Odometer.first_spec p (2*q)
  have k : n≤Odometer.first p (2*q) := by
    by_cases z : Odometer.first p (2*q)<n
    · have := v (a.1 _ z)
      omega
    omega
  refine ⟨k,?_,?_⟩
  · intro f
    by_cases d : b=true
    · exact d
    have z := v (by rw [f,a.2];exact Bool.eq_false_iff.mpr d)
    omega
  intro f
  by_cases z : n<Odometer.first p (2*q)
  · have e' : p n=false := e _ z
    rw [a.2,f] at e'
    contradiction
  omega

theorem won (a : Prompt p n b) (e : Prompt r n (!b)) (l : n<2*q) :
    wins p r q=b := by
  obtain ⟨v,d⟩ := verdict a l
  obtain ⟨w,c⟩ := verdict e l
  unfold wins
  cases b
  · have := c.mpr rfl
    exact decide_eq_false (by omega)
  have := d.mpr rfl
  have y : Odometer.first r (2*q)≠n := fun z => Bool.false_ne_true (c.mp z)
  exact decide_eq_true (by omega)

theorem prompt (g : Octet.Armed x) (s : Signal x t j b)
    (l : 73400320≤u) (e : j+↑u= -1048576) :
    Prompt (probe x t) (u-73400320) b := by
  have z : station t=column t j u := by unfold station column;omega
  constructor
  · intro k v
    rw [probe,z,Nat.add_assoc]
    exact steady g s (by omega) (by omega) (by omega)
  rw [probe,z,show t+73400320+(u-73400320)=t+u by omega]
  exact crossing g s (by omega) l

variable {P w : Word} {H : Prop} (a : Board P w) (m : Nat)
    (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m) (e : a.R=73400320)
include h g l e

theorem watches (i : Nat) :
    Prompt (probe a.x (tick a m i)) (lag a m i-73400320) (TrackTriplet.samples P w i) ∧
    Prompt (probe a.x (epoch a m i)) (lag a m i-73400320) (!TrackTriplet.samples P w i) := by
  obtain ⟨u,_,d⟩ := range a m l e i
  exact ⟨prompt g (signal a m h g l i) (by omega) d,
    prompt g (complement a m h g l i) (by omega) d⟩

theorem winner (i : Nat) :
    race a.x (tick a m i) (span P w m i)=TrackTriplet.samples P w i := by
  have f := watches a m h g l e i
  have v := (range a m l e i).2.1
  exact won f.1 f.2 (by omega)

end Rule30.TrackChime.Pulse.Pair
