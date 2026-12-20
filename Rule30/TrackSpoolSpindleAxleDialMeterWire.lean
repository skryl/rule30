import Rule30.TrackSpoolSpindleAxleDialMeterClock

/-!
Install a receiver below a regular 24-site seam. The unbounded
delay selects the receiver phase, and the final trit advances its
value. Sites farther west are entirely free.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Packet (Has trit)
set_option maxHeartbeats 1250000
set_option maxRecDepth 6600

def install (x y : Row) (j : Int) (a : Nat) : Row := fun i =>
  if i<j-48 then y i else if i<j-24 then (stock (digit a)).testBit (i-(j-48)).toNat else x i

def Input (x : Row) (j : Int) (t : Nat) (b : Bool) :=
  Holds x j t ∧ Border x j ∧ Has (frame x t) j 16 (trit.state (Ruler.pulse (!b)))

def Test (x : Row) (j : Int) (a t : Nat) (b : Bool) :=
  12∣t ∧
    (∀k,12*k≤t → Head (frame x (12*k)) j (digit (a+k))) ∧
    Branch (frame x t) j (digit (a+t/12)) b

variable {x : Row} {j : Int} {a t : Nat} {b : Bool}

theorem preserved (x y : Row) (j : Int) (a t : Nat) :
    ∀i,j-24≤i → frame (install x y j a) t i=frame x t i :=
  Ruler.same (fun i l=>by rw [install,if_neg (by omega),if_neg (by omega)]) t

theorem installed (x y : Row) (j : Int) (a : Nat) : Head (install x y j a) j (digit a) := by
  intro i l
  rw [install,if_neg (by omega),if_pos (by omega),show (j-48+↑i-(j-48)).toNat=i by omega]

theorem run (h : Input x j t b) (y : Row) (a : Nat) : Test (install x y j a) j a t b := by
  have l : 12*(t/12)=t := by have := h.1.aligned;omega
  have c : Clock (install x y j a) j (t/12) := by
    have g := h.1
    rw [←l] at g
    intro k d i e
    rw [preserved _ _ _ _ _ _ (by omega)]
    exact g.clock h.2.1 k d i e
  have v (k : Nat) (e : 12*k≤t) : Head (frame (install x y j a) (12*k)) j (digit (a+k)) :=
    (installed x y j a).elapsed (fun _ p=> c _ (by omega))
  refine ⟨h.1.aligned,v,?_⟩
  have s := v (t/12) (by omega)
  have bdr := c (t/12) (Nat.le_refl _)
  rw [l] at s bdr
  apply branch s bdr
  intro i e
  rw [preserved _ _ _ _ _ _ (by omega)]
  exact h.2.2 i e

def change (x : Row) (j : Int) (p : Bool) :=
  let k := if p then j-30 else j-29
  HiddenTile.Cascade.set x k (!(x k))

theorem changes (x : Row) (j : Int) (p : Bool) :
    let k := if p then j-30 else j-29
    let y := change x j p
    y k=(!(x k)) ∧ (∀i,i≠k → y i=x i) ∧
      (frame y 1 (j-31)≠frame x 1 (j-31) ↔ x (if p then j-29 else j-30)=false) := by
  refine ⟨if_pos rfl,fun i l=>if_neg l,?_⟩
  rw [gate,gate]
  cases p
  · simp only [change,Bool.false_eq_true,if_false,HiddenTile.Cascade.set,
      if_neg (show j-31≠j-29 by omega),if_neg (show j-30≠j-29 by omega),if_pos rfl]
    cases x (j-31) <;> cases x (j-30) <;> cases x (j-29) <;> decide
  simp only [change,if_true,HiddenTile.Cascade.set,
    if_neg (show j-31≠j-30 by omega),if_neg (show j-29≠j-30 by omega),if_pos rfl]
  cases x (j-31) <;> cases x (j-30) <;> cases x (j-29) <;> decide

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
