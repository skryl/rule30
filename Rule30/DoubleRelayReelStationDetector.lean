import Rule30.DoubleRelayReelStationLamp

/-!
Exact all-time recognition. Two sensor samples separated by 101 ticks
disambiguate starts during the flight. Every remaining candidate
would overlap a forced blank interval.
-/
namespace Rule30.DoubleRelay.Reel.Station
open HiddenTile.Holly.Home
open Nand (Pair)
open Feed (Stream trace input)
set_option Elab.async false

def moment (k : Nat) := period*k+910
def marked (x : Row) (k : Nat) := run x (period*k+12) 1=true

variable {x : Row} {f : Stream} {p : Pair} {c : Bool} {i k t : Nat}

theorem Live.listen (h : Live x f i p c) (k u : Nat) (l : u≤9752) :
    run x (moment k+u) sensor=Nine.beat (phase
      (input (trace f i p c k).1 (trace f i p c k).2)) u := by
  rw [moment,Nat.add_assoc,run_add]
  exact (h.again k).ready.hears u l

theorem Live.active (h : Live x f i p c) (k : Nat) :
    phase (input (trace f i p c k).1 (trace f i p c k).2)=0 ↔ marked x k := by
  rw [marked,run_add]
  exact (h.again k).ready.active

theorem Live.matched (h : Live x f i p c) (g : watch x t)
    (a : moment k≤t+486) (l : t+587≤moment k+9752) :
    t=moment k ∧ marked x k := by
  let u := t+486-moment k
  have r := g 486 (by decide)
  have b := g 587 (by decide)
  rw [show Nine.beat 0 486=false by decide,show t+486=moment k+u by unfold u;omega,
    h.listen _ _ (by unfold u;omega)] at r
  rw [show Nine.beat 0 587=true by decide,show t+587=moment k+(u+101) by unfold u;omega,
    h.listen _ _ (by unfold u;omega)] at b
  obtain ⟨q,e⟩ := MovingReel.watch.drop r b
  exact ⟨by unfold u at e;omega,(h.active k).mp q⟩

theorem Live.impossible (h : Live x f i p c) (g : watch x t)
    (a : t+486<moment k) (l : moment k≤t+4096) : False := by
  let v := period*k+658-t
  obtain ⟨u,b⟩ := Nine.high v
  unfold moment at a l
  rw [←g _ (by unfold v;omega),show t+(v+u.val)=period*k+(658+u.val) by unfold v;omega,
    run_add,(h.again k).ready.blank] at b
  contradiction

theorem Live.heard (h : Live x f i p c) (t : Nat) :
    watch x t ↔ ∃ k,t=moment k ∧ marked x k := by
  constructor
  · intro g
    have a : 910≤t+486 := by
      apply Decidable.byContradiction
      intro z
      exact h.impossible g (k:=0) (by unfold moment;omega) (by unfold moment;omega)
    let k := (t+486-910)/period
    have z : moment k≤t+486 ∧ t+486<moment (k+1) := by unfold k moment period;omega
    have l : t+587≤moment k+9752 := by
      apply Decidable.byContradiction
      intro v
      exact h.impossible g z.2 (by unfold moment period at *;omega)
    exact ⟨k,h.matched g z.1 l⟩
  rintro ⟨k,rfl,e⟩ j l
  rw [h.listen _ _ (by omega),(h.active k).mpr e]

theorem Live.detect (h : Live x f i p c) (t : Nat) :
    lamp.fires (run x t) ↔ ∃ k,t=moment k ∧ marked x k := by
  constructor
  · exact fun e => (h.heard t).mp (lamp.confirmed e)
  rintro ⟨k,rfl,e⟩
  rw [marked,run_add] at e
  rw [moment,run_add]
  exact (h.again k).ready.emitted e

theorem Live.equivalent (h : Live x f i p c) (t : Nat) :
    lamp.fires (run x t) ↔ watch x t := (h.detect t).trans (h.heard t).symm

theorem Live.answer (h : Live x f i p c) (t : Nat) :
    lamp.fires (run x t) ↔ ∃ k,t=moment k ∧ run x (period*(k+1)) 3=false := by
  rw [h.detect]
  apply exists_congr
  intro k
  have e := (h.feedback k).2.2.2
  rw [marked,e]
  simp

end Rule30.DoubleRelay.Reel.Station
