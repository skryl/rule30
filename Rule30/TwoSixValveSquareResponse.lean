import Rule30.TwoSixValveSquareLatch

/-!
A deterministic two-predicate response. No counter magnitude,
future record or arrival date is supplied. The selected register
changes zero status, the other is clamped to zero or one. Ordinary
dispatches then run indefinitely, with new interventions available.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Line Listen)
open Dual.Pulse (conditional)
variable {m : Nat}

def Respond (s : Board) (p : Table m) (v : Machine m) (z : Line) (q : Machine m) :=
  Recover (changed s p v z 1) v.first (span (axis p v)) (latch s p v z) q

def result (p : Table (count m)) (v : Machine (count m)) (c : Ray.State m) :=
  revised p v (clamp c) (request c (axis p v))

variable {s : Board} {p : Table m} {v q w : Machine (count m)} {z : Line} {c : Ray.State m}

theorem Respond.unique (e : Respond s (table p) v z q) (t : Respond s (table p) v z w) : q=w :=
  Recover.unique e t

theorem finite (h : Calibrated s) (u : Head s) (e : Switch s p v c z) :
    ∃ q, Respond s (table p) v z q ∧
      Restored s (table p) v z 1 (clamp c) (request c (axis (table p) v)) q := by
  obtain ⟨_,f,_⟩ := e.state.entry
  obtain ⟨q,g⟩ := repair_pair (c:=clamp c) (d:=1) h u e.state.pc f (clamped _ _ c e.state.low)
    e.listen e.room (opposite c _)
  exact ⟨q,by rw [Respond,latched h e];exact g.repair,g⟩

theorem resolved (h : Calibrated s) (u : Head s) (e : Switch s p v c z)
    (a : Respond s (table p) v z q) :
    Restored s (table p) v z 1 (clamp c) (request c (axis (table p) v)) q := by
  obtain ⟨_,b,f⟩ := finite h u e
  rw [a.unique b]
  exact f

theorem launches (h : Calibrated s) (u : Head s) (e : Switch s p v c z)
    (a : Respond s (table p) v z q) (d : conditional (p c.pc)) :
    ∃ y, Listen (changed s (table p) v z 1) q.port y ∧
      (Dual.branch (changed s (table p) v z 1) q y (table p)).2≠
      (Dual.branch s v z (table p)).2 := by
  have g := resolved h u e a
  have l : conditional (table p v.pc) := by
    rw [e.state.pc,at_ready]
    obtain ⟨_,_,t|t⟩ := d <;> rw [t,enter] <;> exact ⟨_,_,by first | left;rfl | right;rfl⟩
  obtain ⟨y,f⟩ := g.data.listen
  exact ⟨y,f,by rw [g.receive h e.listen f];exact Dual.Pulse.changed s z 1 l⟩

theorem correct_response (h : Calibrated s) (u : Head s) (e : Switch s p v c z)
    (a : Respond s (table p) v z q) :
    Halts (Two.step p) (Two.stopped p) (result (table p) v c) ↔
    alarmAfter (changed s (table p) v z 1) (table p) q := (resolved h u e a).correct

theorem reusable (h : Calibrated s) (u : Head s) (e : Switch s p v c z)
    (a : Respond s (table p) v z q) (n : Nat) :
    let t := changed s (table p) v z 1
    ∃ w y, Continue t (table p) q (2*(n+1)) w ∧
      Switch t p w (iterateSource (Two.step p) (result (table p) v c) (n+1)) y :=
  (resolved h u e a).reusable n

def literals : Bool → Bool → List Nat
  | false, false => [1]
  | false, true => [5,3,3]
  | true, false => [0,5,4]
  | true, true => [4,4,1,4,4]

theorem decoded (x y : Bool) :
    (word (2*x.toNat) (2*y.toNat)).map Dual.symbol=literals x y := by
  decide +revert +kernel

end Rule30.Two.Six.Valve.Square
