import Rule30.TwoReachRaceFinal
import Rule30.TwoColumnBlindFive
import Rule30.TwoColumnTwin

/-!
Explicit first-halt cutoffs for one through five labels. Only one
such bound is needed to let the winning condition and time-equality
condition compare against an arbitrary unrestricted second table.
-/
namespace Rule30.Two.Reach.Race
open Rule30.Two.Column.Path (complete)
open Feedback.Five (State detector)

def Shape.limit (d : Shape) :=
  match d.m with
  | 0 => 1
  | 1 => d.b+1
  | 2 => max (3*d.b) (d.b+3)
  | 3 => 40*d.b
  | _ => Rule30.Two.Column.Path.Blind.cap d.b

private theorem single (q : Ray.Label 0) (b : Nat) : complete q b 1 := by
  intro p s _ _ i a
  apply Nat.lt_of_not_ge
  intro u
  have z := a.1
  have eq : (iterateSource (step p) s i).pc=s.pc :=
    Fin.ext (by have := (iterateSource (step p) s i).pc.isLt;have := s.pc.isLt;omega)
  rw [stopped,eq] at z
  exact a.2 0 (by omega) z

theorem Shape.complete_to_five {d : Shape} (g : d.m+1≤5) : d.Total d.limit := by
  obtain ⟨m,q,b⟩ := d
  change m+1≤5 at g
  match m with
  | 0 => exact single q b
  | 1 => exact Rule30.Two.Column.Path.Twin.cutoff q b
  | 2 => exact Rule30.Two.Column.Path.Route.cutoff q b
  | 3 => exact Rule30.Two.Column.Path.Height.four q b
  | 4 => exact Rule30.Two.Column.Path.Blind.five q b
  | _+5 => omega

variable {d e : Shape} (x : Job d) (y : Job e)
def cutoff (d e : Shape) := max d.limit e.limit

theorem covers (u : d.m+1≤5) (v : e.m+1≤5) :
    d.Total (cutoff d e) ∧ e.Total (cutoff d e) := by
  have a := Shape.complete_to_five u
  have b := Shape.complete_to_five v
  exact ⟨fun f s eq g h t => Nat.lt_of_lt_of_le (a f s eq g h t) (Nat.le_max_left _ _),
    fun f s eq g h t => Nat.lt_of_lt_of_le (b f s eq g h t) (Nat.le_max_right _ _)⟩

theorem finite_row (p : Plan) (s : State) (u : d.m+1≤5) (v : e.m+1≤5) :
    (encode x y p s (cutoff d e)).row []=row x y p s :=
  installed x y p (covers u v).1 (covers u v).2 s

namespace Station

theorem first_five (u : d.m+1≤5) (t : Nat) :
    (detector.fires (run ((install x y order d.limit 0 first).row []) t) ↔
      t=date d e order d.limit ∧ Wins x y) ∧
    (detector.fires (run ((install x y equality d.limit 4 stop).row []) t) ↔
      t=date d e equality d.limit ∧ EqualTime x y) :=
  ⟨wins x y (Shape.complete_to_five u) t,tie x y (Shape.complete_to_five u) t⟩

theorem both_five (u : d.m+1≤5) (v : e.m+1≤5) (t : Nat) :
    detector.fires (run ((install x y order (cutoff d e) 0 both).row []) t) ↔
      t=date d e order (cutoff d e) ∧ x.Halts ∧ y.Halts :=
  joint_halt x y (covers u v).1 (covers u v).2 t

end Station
end Rule30.Two.Reach.Race
