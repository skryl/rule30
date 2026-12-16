import Rule30.MovingReelLamp

/-! No clock, polling window or operation counter is needed by
the spatial detector. Its exact firing times follow from two
separated samples and the common run of zeros before departure. -/
namespace Rule30.MovingReel
open HiddenTile HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass (stock bit)

def moment (k : Nat) := period*k+1103

variable {x : Row} {s : Register} {p : Program} {k t : Nat}

theorem Station.listen (h : Station x p 0 s) (k u : Nat) (l : u≤10526) :
    run x (moment k+u) (-948)=Nine.beat
      (departure (p k (s.history p 0 k).tally)) u := by
  rw [moment,Nat.add_assoc,run_add]
  have a := (h.each k).ready.hears u l
  rwa [Nat.zero_add] at a

theorem watch.drop {i : Holly.Phase} {u : Nat}
    (a : Nine.beat i u=false) (b : Nine.beat i (u+101)=true) : i=0 ∧ u=486 := by
  rw [Nine.beat] at a b
  apply Decidable.byContradiction
  intro h
  have e : Rotor.Front.Pair.Compass.stock (66+u) (-85-↑u)=Rotor.Front.Pair.Compass.stock (66+(u+101)) (-85-↑(u+101:Nat)) := by
    rw [Rotor.Front.Pair.Compass.stock,Rotor.Front.Pair.Compass.stock]
    exact bit.same (by omega)
  rw [if_neg h,e] at a
  rw [a] at b
  split at b <;> contradiction

theorem Station.matched (h : Station x p 0 s) (g : watch x t)
    (a : moment k≤t+486) (l : t+587≤moment k+10526) :
    t=moment k ∧ (s.history p 0 (k+1)).a=true := by
  let u := t+486-moment k
  have r := g 486 (by decide)
  have b := g 587 (by decide)
  rw [show Nine.beat 0 486=false by decide,show t+486=moment k+u by unfold u;omega,
    h.listen _ _ (by unfold u;omega)] at r
  rw [show Nine.beat 0 587=true by decide,show t+587=moment k+(u+101) by unfold u;omega,
    h.listen _ _ (by unfold u;omega)] at b
  obtain ⟨q,e⟩ := watch.drop r b
  rw [Register.history,Nat.zero_add]
  exact ⟨by unfold u at e;omega,(departure.zero _).mp q⟩

theorem Station.impossible (h : Station x p 0 s) (g : watch x t)
    (a : t+486<moment k) (l : moment k≤t+4096) : False := by
  let v := period*k+851-t
  obtain ⟨u,b⟩ := Nine.high v
  unfold moment at a l
  rw [←g _ (by unfold v;omega),show t+(v+u.val)=period*k+(851+u.val) by unfold v;omega,
    run_add,(h.each k).ready.blank] at b
  contradiction

theorem Station.sounded (h : Station x p 0 s) (t : Nat) :
    watch x t ↔ ∃ k,t=moment k ∧ (s.history p 0 (k+1)).a=true := by
  constructor
  · intro g
    have a : 1103≤t+486 := by
      apply Decidable.byContradiction
      intro c
      exact h.impossible g (k:=0) (by unfold moment;omega) (by unfold moment;omega)
    let k := (t+486-1103)/period
    have z : moment k≤t+486 ∧ t+486<moment (k+1) := by unfold k moment period;omega
    have l : t+587≤moment k+10526 := by
      apply Decidable.byContradiction
      intro c
      exact h.impossible g z.2 (by unfold moment period at *;omega)
    exact ⟨k,h.matched g z.1 l⟩
  rintro ⟨k,rfl,e⟩ j l
  rw [Register.history,Nat.zero_add] at e
  rw [h.listen _ _ (by omega),(departure.zero _).mpr e]

theorem Station.detect (h : Station x p 0 s) (t : Nat) :
    lamp.fires (run x t) ↔ ∃ k,t=moment k ∧ (s.history p 0 (k+1)).a=true := by
  constructor
  · exact fun e => (h.sounded t).mp (lamp.confirmed e)
  rintro ⟨k,rfl,e⟩
  rw [moment,run_add]
  exact (h.each k).ready.emitted e

theorem Station.answer (h : Station x idle 0 s) (t : Nat) :
    lamp.fires (run x t) ↔ ∃ k,t=moment k ∧ run x (period*k+14) (-6)=false := by
  rw [h.detect]
  apply exists_congr
  intro k
  obtain ⟨_,_,_,e,_⟩ := h.read k
  rw [Register.history,idle,Register.advance_id,e,Register.next]
  simp [Register.answer]

end Rule30.MovingReel
