import Rule30.HiddenFollowRotorCellRead
import Rule30.HiddenFollowPhaseTapOrbit

/-!
The stationary first marker is itself a live register contact.
On one ordinary orbit its value continues to be read arbitrarily far
beyond the alarm. An independent assignment at any later contact can
steer all subsequent reports.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Cell
open HiddenTile
open HiddenTile.Relay (put)
open Pair (Bits Initial)
open Gate (start station rail atGate date)
open Ruler (frame)

variable {x : Row} {k : Nat} {u d : Bool} {f g : Bits}

theorem carry (h : Target x k d u) (a : Bool) :
    Tap.Ready (run (send x k a) (date k-atGate k)) (station-519) (!a) := by
  have z := h.edit 1539 a
  obtain ⟨e,r⟩ := proceed z (carried d u a).1 (carried d u a).2
  have b : Bridge.Arrival (send x k a) (rail k) 430 (Gate.state a) (delay a) :=
    ⟨e,r,by cases a <;> decide⟩
  let n := 2*Gate.blocks k
  let v := Gate.route (Gate.blocks k)
  have g := b.go (v:=v) (z.2 n)
  have s : Tap.Supply (send x k a) (rail k-↑(distance v)) (430+13*v.length) := by
    intro m
    have w : Cold (send x k a) (rail k) 430 (v++List.replicate m true) := by
      rw [show v=List.replicate n true by rfl,List.replicate_append_replicate]
      exact z.2 _
    exact w.skip
  have y := (s.wait g.1 g.2.2).arrive g.2.1
  rw [←Ruler.add] at y
  have w := Gate.rails (Gate.blocks k) a
  have vtime : delay a+elapsed (Gate.state a) v+
      (Tap.start (finish (Gate.state a) v)+1)=date k-atGate k := by
    rw [show v=Gate.route (Gate.blocks k) by rfl,w.2,w.1]
    have f : delay a+(Tap.start (Gate.state a)+1)=1652 := by cases a <;> decide
    unfold date atGate start Gate.blocks
    omega
  rw [vtime,show finish (Gate.state a) v=Gate.state a from w.1,
    show Tap.value (Gate.state a)=(!a) by cases a <;> decide] at y
  have c := y.physical
  rwa [show rail k-↑(distance v)-↑(span true)+↑(date k-atGate k:Nat)=station-519 by
    rw [show span true=1194 by rfl]
    unfold v Gate.route
    rw [length]
    unfold Gate.blocks rail atGate start date station
    omega] at c

theorem ready (d : Bool) (h : Initial f g k) :
    Tap.Ready (run (machine f g d) (date k)) (station-519) d := by
  obtain ⟨_,w⟩ := (active d h).begin
  have g := (update w d).2
  rw [change,untouched (read w),←run_add,show sample k+109=atGate k by unfold sample atGate;omega] at g
  have r := carry g (!d)
  rwa [send,untouched (raw g),←run_add,
    Nat.add_sub_of_le (by unfold date atGate start;omega),Bool.not_not] at r

def point (n : Nat) := station-612*↑n

theorem store (d : Bool) (h : Initial f g k) (n : Nat) :
    let y := run (machine f g d) (date k+1776*n)
    y (point n)=d ∧ ∀b m,run (put y (point n) b) (1776*m) (point (n+m))=b := by
  have s := ((ready d h).repeat n).physical
  rw [←run_add,show station-519-2388*↑n+↑(1776*n:Nat)=point n-519 by unfold point;omega] at s
  refine ⟨s.here,fun b m => ?_⟩
  have r := (s.assign b).read m
  rwa [show point n-519+519-612*↑m=point (n+m) by unfold point;omega] at r

end Rule30.HiddenFollow.Phase.Rotor.Cell
