import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualEdit

/-!
At positive charge, changing the generated release pin selects the
fixed point 2 instead of the full 8-cycle and inverts the release
signal. The stationary program starts with input 0 in that same trial.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open Ruler (frame)
open Packet (Has)
open Zero (Pending)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600

variable {x y : Row} {j : Int} {T n k : Nat} {v : Bool}

theorem still (k : Nat) : Guard.Octet.runReg false true 2 k=2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Guard.Octet.runReg,ih]; rfl

theorem shifted (u : Ready (interior x y j T) (Guard.edge j T) (128*n) v)
    (g : 0<n) (l : k≤n) :
    Has (Rule30.run (trial (entry x y j T) T) (12288*k)) (spot k) 5 (five (!(high n k v))) := by
  have p := Guard.Octet.altered (b:=true) (d:=true) (q:=2) u.1 u.2 g 0 (k:=k) (by omega)
  rw [Nat.zero_add,
      show Guard.Octet.keyAfter true 0=false by rfl,
      show Guard.Octet.modeAfter true 0=true by rfl,
      show Guard.Octet.dataAfter (Guard.Octet.runReg true true 2 0) 0=2 by rfl,
      still,show Guard.Octet.output (Guard.Stride.output false (decide (k=n)) v) true 2=
        five (!(high n k v)) by
        unfold high
        cases decide (k=n) <;> cases v <;> rfl] at p
  intro i e
  rw [transform,Guard.probe,frame,Int.sub_add_cancel,p _ e,
    show Guard.edge j T-197+↑(Guard.Octet.observation k)+↑i=
      Guard.edge j T-58+(spot k+↑i) by unfold Guard.Octet.observation spot;omega]

def Frozen (x : Row) (n : Nat) (v : Bool) :=
  ∀k, k≤n →
    let z := Rule30.run x (12288*k)
    state z (spot k)=2 ∧ z (spot k+2)=true ∧ z (spot k+4)=(!(high n k v))

theorem freeze (h : Pending x j (T+wait (128*n) v) true) (a : 12∣T)
    (y : Row) (g : 0<n) :
    let z := entry x y j T
    Journey z y T n v ∧ Contact.Landed (trial z T) y false 2 ∧ Frozen (trial z T) n v := by
  have e := both h a y
  have f := e.control
  rw [answer,decide_eq_false (by omega : n≠0),Bool.false_and,Bool.not_false,Bool.not_true] at f
  refine ⟨e,f,?_⟩
  intro k l
  dsimp only [state]
  have q := shifted (land h a y).1 g l
  have w := q 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at w
  erw [←w,←q 1 (by decide),←q 3 (by decide),←q 2 (by decide),←q 4 (by decide)]
  cases high n k v <;> exact ⟨rfl,rfl,rfl⟩

theorem exampleTrial (y : Row) (g : 0<n) (v : Bool) :
    Journey (board y n v) y 0 n v ∧
      Contact.Landed (trial (board y n v) 0) y false 2 ∧ Frozen (trial (board y n v) 0) n v := by
  rw [board,show 1024*n=8*(128*n) by omega]
  exact freeze (input 56 (128*n) v) (by decide) y g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
