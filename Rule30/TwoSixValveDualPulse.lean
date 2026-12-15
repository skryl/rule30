import Rule30.TwoSixValveDualResult

/-!
A single altered physical cell, followed by ordinary Rule 30.
In the moving frame the rightmost altered site stays fixed. The
leftmost possible effect moves at most two positions per tick.
-/
namespace Rule30.Two.Six.Valve.Dual.Pulse
open Ray.Field (Board Calibrated)
open Ruler (frame)
open Track (Line Port Found)
open Arithmetic (Tape)

abbrev History := Nat → Row

def actual (s : Board) : History := frame s.row

def flip (x : Row) (j : Int) : Row := force x j (!x j)

def edit (s : Board) (t : Nat) (j : Int) : History := fun k =>
  if k<t then actual s k else frame (flip (actual s t) j) (k-t)

variable {s : Board} {x : Row} {j i : Int} {k t b d l n : Nat}

theorem exactly (x : Row) (j i : Int) : flip x j i≠x i ↔ i=j := by
  by_cases e : i=j <;> simp [flip,force,e]

theorem before (h : k<t) : edit s t j k=actual s k := if_pos h

theorem at_time (s : Board) (t : Nat) (j : Int) :
    edit s t j t=flip (actual s t) j := by
  simp [edit,Ruler.origin]

theorem follows (s : Board) (t : Nat) (j : Int) (k : Nat) :
    edit s t j (t+k)=frame (edit s t j t) k := by
  rw [at_time,edit,if_neg (by omega),Nat.add_sub_cancel_left]

theorem east (h : t≤k) : Rightmost (edit s t j k) (actual s k) j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [follows,at_time,actual,Ruler.add]
  apply Ruler.front
  exact ⟨(exactly ..).mpr rfl,fun i g => Classical.byContradiction (fun e => by
    have := (exactly ..).mp e;omega)⟩

theorem west (g : i+2*(↑k-↑t)<j) :
    edit s t j k i=actual s k i := by
  by_cases e : k<t
  · rw [before e]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  rw [follows,at_time,actual,Ruler.add]
  apply light_cone
  intro v _ b
  exact Classical.byContradiction (fun y => by have := (exactly ..).mp y;omega)

theorem gap (h : Calibrated s) (e : l≤n) : s.tap n+↑n≤s.tap l+↑l := by
  induction e with
  | refl => exact Int.le_refl _
  | @step n _ ih =>
    have := h.rays.earlier (Nat.lt_succ_self n)
    omega

theorem span (h : Calibrated s) {z : Line} (f : Found s (n+1) z) :
    n+3≤Track.distance z := by
  obtain ⟨a,b⟩ := f.sound h
  have x := (Track.initial h).begin
  change s.tap 0<14 at x
  have y := gap h (Nat.zero_le n)
  rw [Track.distance,a.prev b]
  omega

/-- A check with its raw observations supplied as a space-time history. -/
def check (X : History) (z : Line) (u : Port) (goal : Tape) (b : Nat) :=
  Track.pulse (fun k => X k (z.sites (u.width-1))) u.ref b &&
    decide (∀ j : Fin 6, X b (z.sites (u.width+j.val))=goal j.val)

theorem standard (s : Board) (z : Line) (u : Port) (goal : Tape) :
    check (actual s) z u goal=Track.check s z u 6 goal := rfl

end Rule30.Two.Six.Valve.Dual.Pulse
