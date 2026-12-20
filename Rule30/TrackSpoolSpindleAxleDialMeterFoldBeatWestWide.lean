import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestLatch

/-!
Execute the programmed western pulses, keeping the adjacent
channel in the same physical register as the primary accumulator.
The number of tracked rays is arbitrary.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Commands (Op)
open Packet (Has)
set_option maxRecDepth 5600
set_option maxHeartbeats 3500000

def pulse (q : Op) := q.1.toNat+2*q.2.toNat
def broad (v : Nat) (q : Op) := Packet.evolve (Plan.Packed.join 1 2 (pulse q) v) 1

structure Wide (x : Row) (u : List Op) (t w r : Nat) : Prop where
  left : Carrier.Agree 0 x (Commands.program u t)
  data : Has x 1 w r

variable {x : Row} {t w r : Nat} {q : Op} {u v : List Op}

theorem Wide.command (h : Wide x (q::u) t w r) : Has x (-1) 2 (pulse q) := by
  have l := h.left
  rw [Commands.program] at l
  have a : Commands.pair x 0=q := by
    rw [show Commands.pair x 0=Commands.pair (Commands.undo q (Commands.program u (t+1))) 0 by
      unfold Commands.pair;rw [l _ (by decide),l _ (by decide)],Commands.prepared,Commands.back]
  rw [←a]
  intro i hi
  have e : ∀a b,(pulse (a,b)).testBit 0=a ∧ (pulse (a,b)).testBit 1=b := by decide
  match i with
  | 0 => exact (e (x (-1)) (x 0)).1
  | 1 => exact (e (x (-1)) (x 0)).2

theorem Wide.next (h : Wide x (q::u) t w r) :
    Wide (ray x 1) u (t+1) w (broad r q) := by
  have l := h.left
  rw [Commands.program] at l
  refine ⟨fun j hj => (l.after _ _ hj).trans (Commands.advance_undo q _ _ hj),?_⟩
  have f := (h.command.append h.data).after (m:=w) 1 (by omega)
  intro i hi
  rw [broad,f i hi,ray,show (-1:Int)+↑(1:Nat)+↑i=1+↑i-↑(1:Nat) by omega]

theorem Wide.execute (h : Wide x (u++v) t w r) :
    Wide (ray x u.length) v (t+u.length) w (u.foldl broad r) := by
  induction u generalizing x t r with
  | nil => rwa [List.length_nil,Nat.add_zero,List.foldl_nil,
      show ray x 0=x by funext j; simp [ray,Rule30.run]]
  | cons q u ih =>
    rw [List.cons_append] at h
    rw [List.foldl_cons,List.length_cons,show u.length+1=1+u.length by omega,Carrier.add,
      show t+(1+u.length)=t+1+u.length by omega]
    exact ih h.next

theorem enlarge {b : Bool} (h : Gates.Ready x u t (Gates.acc b)) :
    Wide x u t 22 (Plan.Packed.join 1 14 0 (pack x)) ∧ (pack x).testBit 0=b := by
  have k : Has x 1 14 0 := by
    intro i hi
    rw [h.data.blank _ (by omega) (by omega)]
    simp
  exact ⟨⟨h.left,k.append (packed _)⟩,(packed x 0 (by decide)).trans h.data.value⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
