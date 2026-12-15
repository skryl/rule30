import Rule30.DoubleTapePentLoop

/-!
A common 6566-tick implementation of every five-state map.
The two lowest phases retain the full trit openings.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Two.Feedback

def table (f : State → State) : Loop :=
  ⟨Five.Device.map (fun s => encode (f (label s)))⟩

theorem unlabel (q : State) : label (label q)=q := by decide +revert +kernel

theorem table_next (f : State → State) (q : State) : (table f).next q=f q := by
  unfold Loop.next table
  rw [Five.Device.apply_map,decode_encode,unlabel]

theorem table_period (f : State → State) : (table f).period=6566 := by
  unfold Loop.period table
  rw [Five.Device.cost_map]

theorem transfer {f : State → State} {q : State} {x y : Row}
    (l : Down x ((table f).make y)) (h : Mode x q) :
    Down (run x 6566) y ∧ Mode (run x 6566) (f q) := by
  have t := (Loop.send (p:=table f) l h).2
  rwa [table_next,table_period] at t

theorem Mode.zero {x : Row} (h : Mode x 0) : Three.Mode x 0 := by
  refine ⟨h.now,?_⟩
  rw [show Three.age 0=0 by rfl,Ruler.origin]
  exact h.now

theorem Mode.one {x : Row} (h : Mode x 1) : Three.Mode x 1 :=
  ⟨h.now,h.later 1 (by decide) (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
