import Rule30.TwoFiveVelocityTimer

/-! The arriving Compass zero supplies a direct signed write.
Positive counts instead hold through restored arithmetic openings.
Only nineteen input rays are required at the decisive gate. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction (prepared paired gateWord rawPair preWord change second)
open Packet Plan.Packed
open Ruler (frame)

def word (p u v : Bool) := join 1 17 (preWord p u v) 0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem table (p u v : Bool) (d : Fin 128) :
    let a := word p u v
    let b := Packet.evolve (join 1 19 a d.val) 12
    (a.testBit 16 ^^ (a.testBit 17 || a.testBit 18))=true ∧
      rawPair (b.testBit 1) (b.testBit 0)=(rawPair u v+Direction.change p true)%4 := by
  cases p <;> cases u <;> cases v <;> decide +revert

variable {x : Row} {p u v : Bool} {m n : Nat}

theorem fire (h : Has x 184 19 (word p u v)) :
    frame x 1 200=true ∧ second (frame x 12)=(rawPair u v+Direction.change p true)%4 := by
  let s := Center.Reverse.word x 203 7
  have hs : s<128 := Center.Reverse.short ..
  have k : Has x 203 7 s := fun _ hi => Center.word_bit _ _ hi
  have e := (h.append k).after (m:=2) 12 (by decide)
  have f := table p u v ⟨s,hs⟩
  have a := h 16 (by decide)
  have b := h 17 (by decide)
  have c := h 18 (by decide)
  change _=x 200 at a
  change _=x 201 at b
  change _=x 202 at c
  constructor
  · change (x 200 ^^ (x 201 || x 202))=true
    rw [←a,←b,←c]
    exact f.1
  have y := e 1 (by decide)
  have z := e 0 (by decide)
  change _=frame x 12 185 at y
  change _=frame x 12 184 at z
  rw [second,←y,←z]
  exact f.2

theorem Tap.gate (a : Tap x p u v) (r : Record 0 x) :
    Has (frame (inlet x) 5910) 184 19 (word p u v) := by
  have f := (Direction.paired.install p false (!p) u v).prepare.2
  have l : Has (frame (inlet x) 5910) 184 17 (preWord p u v) := by
    intro i hi
    rw [a.quiet r _ (by omega) _ (by omega) (by omega),prepared,←Ruler.add]
    exact (f i hi).symm
  have h : Has (frame (inlet x) 5910) 201 2 0 := by
    intro i hi
    rw [a.arrives r _ (by omega) _ (by omega) (by omega),if_pos rfl]
    simp
  exact l.append h

def Trial (y : Row) (p u v hit : Bool) :=
  second (frame y 24)=rawPair u v ∧
  frame y 5911 200=hit ∧
  second (frame y 5922)=(rawPair u v+Direction.change p hit)%4

theorem Tap.immediate (a : Tap x p u v) (r : Record 0 x) :
    Trial (inlet x) p u v true := by
  have f := (Direction.paired.install p false (!p) u v).prepare.1
  obtain ⟨b,c⟩ := fire (a.gate r)
  rw [←Ruler.add] at b c
  refine ⟨?_,b,c⟩
  rw [second,a.quiet r _ (by omega) _ (by omega) (by omega),
    a.quiet r _ (by omega) _ (by omega) (by omega),prepared,←Ruler.add]
  exact f

theorem Tap.command (a : Tap x p u v) (r : Record (size n) x) (le : m≤n) :
    Trial (frame (inlet x) (129280*m)) p u v (decide (m=n)) := by
  cases n with
  | zero =>
    rw [show m=0 by omega,Nat.mul_zero,Ruler.origin,decide_eq_true rfl]
    exact a.immediate r
  | succ n =>
    obtain ⟨old,hit,new⟩ := ((a.timer r).remaining le).command
    rw [old,hit] at new
    rw [show decide (m=n+1)=decide (n+1-m=0) by exact decide_eq_decide.mpr (by omega)]
    exact ⟨old,hit,new⟩

end Rule30.Two.Feedback.Five.Arrival
