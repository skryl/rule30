import Rule30.LampStopBorrowToggleContactStrideReturn

/-!
Replacing just the actual contact at an earlier visit selects the
bit retained by every later launch. A second preparation is used
only to prove the trajectory of this one-cell diagnostic edit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
open Ruler (frame)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable {z : Row} {n k N i : Nat} {j : Int} {v b : Bool}

private def switched (z : Row) (j : Int) (d : Bool) : Row := fun r =>
  if r<j-193 then Zero.rewind (drive d) (j-193) 42 (frame z 42) r
  else if r=j-193 then (seed d).testBit 0 else z r

private theorem east (z : Row) (j : Int) (d : Bool) : ∀r,j-192≤r → switched z j d r=z r := by
  intro r l
  rw [switched,if_neg (by omega),if_neg (by omega)]

private theorem usable (h : Ready z j n v b) (d : Bool) :
    Ready (switched z j d) j n v d := by
  constructor
  · intro r l u t g
    rw [Ruler.same (east z j d) _ _ (by omega),Ruler.same (east z j d) _ _ (by omega)]
    exact h.active r l u t g
  · intro r l s g
    rw [Ruler.same (east z j d) _ _ (by omega)]
    exact h.phase r l s g
  intro i f
  by_cases e : i=0
  · rw [e,Int.natCast_zero,Int.add_zero,switched,if_neg (by omega),if_pos rfl]
  rw [east _ _ _ _ (by omega),←h.plate i f,seed,seed,Nat.testBit_xor,Nat.testBit_xor,
    Nat.testBit_bool_to_nat,Nat.testBit_bool_to_nat]
  simp [e]

private theorem actual (h : Ready z j (stride N*n) v b) (l : 0<n) (d : Bool) :
    frame (switched z j d) 42=put (frame z 42) (j-193) d := by
  have g := sample ((usable h d).stock (Nat.zero_le n))
  rw [stepTime,Nat.mul_zero,Ruler.origin,decide_eq_false (by omega : (0:Nat)≠n),
    show output d false v=d by cases d <;> rfl] at g
  funext r
  by_cases e : r=j-193
  · rw [e,put,if_pos rfl]
    exact g.2
  rw [put,if_neg e]
  by_cases u : r<j-193
  · exact Zero.restored (y:=frame z 42) (by intro s p;rw [switched,if_pos p]) g.1 r u
  exact Ruler.same (east z j d) _ _ (by omega)

theorem Ready.edit (h : Ready z j (stride N*n) v b) (l : 0<n) (d : Bool) (u : k≤n) :
    let y := frame (put (frame z 42) (j-193) d) (stepTime N k)
    y (j-193)=output d (decide (k=n)) v ∧ Window y (frame z 42) (j-193) N := by
  have f := (usable h d).visit u
  rw [actual h l d] at f
  exact ⟨f.1,fun i e q => (f.2 i e q).trans (if_neg (by omega))⟩

theorem Ready.changed (h : Ready z j (stride N*n) v b) (l : i<n)
    (d : Bool) (u : i+k≤n) :
    let x := frame (frame z 42) (stepTime N i)
    let y := frame (put x (j-193) d) (stepTime N k)
    y (j-193)=output d (decide (i+k=n)) v ∧ Window y (frame z 42) (j-193) N := by
  have f := (h.later (Nat.le_of_lt l)).edit (by omega) d (k:=k) (by omega)
  simp only [←Ruler.add,Nat.add_comm (stepTime N i) 42,
    show decide (k=n-i)=decide (i+k=n) by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega] at f
  have a := (h.visit (Nat.le_of_lt l)).2
  rw [←Ruler.add] at a
  dsimp only
  rw [←Ruler.add]
  exact ⟨f.1,fun t e q => (f.2 t e q).trans (a _ e q)⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Stride
