import Rule30.ClockAlarmProgram

/-!
A single input cell, two fixed backgrounds and a fixed alarm.
The comparison and all downstream gates use ordinary Rule 30.
The limit is the finite, prearranged program and its promised
score range. An unbounded writable store is a separate problem.
-/
namespace Rule30.ClockAlarm
open ClockSelector (address encode pin Code)
open ForwardLoom.Weave (score Script)

variable {w : Script} {k : Nat} {v : Bool}

theorem left (w : Script) (k : Nat) (v : Bool) (g : Code) (i : Int)
    (hi : i< -6*↑(deadline (finish w k g))) :
    seed w k v g i = decide (i%2=0) := west _ _ _ _ hi

theorem right (w : Script) (k : Nat) (v : Bool) (g : Code) (i : Int)
    (hi : input w k g ≤ i) : seed w k v g i = if i=input w k g then v else false := by
  have a : seam (ray g) (finish w k g) ≤ address w k := by unfold seam ray address; omega
  unfold input at hi
  rw [seed,install,shift,wall_high _ _ _ _ (by omega), ClockSelector.east _ _ _ _ _ (by omega),
    pin,input]
  simp only [show i+place (ray g) (finish w k g)=address w k ↔
     i=address w k-place (ray g) (finish w k g) by omega]

theorem one (w : Script) (k : Nat) (g : Code) (i : Int) :
    seed w k false g i ≠ seed w k true g i ↔ i=input w k g := by
  have a : seam (ray g) (finish w k g) ≤ address w k := by unfold seam ray address; omega
  by_cases lt : i+place (ray g) (finish w k g)<seam (ray g) (finish w k g)
  · unfold seed install shift wall Quad.Glider.Courier.paste input
    rw [if_pos lt,if_pos lt]
    simp [show i≠address w k-place (ray g) (finish w k g) by omega]
  unfold seed install shift input
  rw [wall_high _ _ _ _ (by omega),wall_high _ _ _ _ (by omega),ClockSelector.single]
  omega

/-- The identity program rings exactly on a strict excess above the
given lower bound. No external clock is supplied to the alarm. -/
theorem excess (h : k≤score w v) : Rings (seed w k v []) ↔ k<score w v := by
  rw [alarm h,output]
  change decide (score w v=k)=false ↔ _
  simp only [decide_eq_false_iff_not]
  omega

/-- Threshold zero removes the promise on both input values. -/
theorem positive (w : Script) (v : Bool) :
    Rings (seed w 0 v []) ↔ 0<score w v := excess (Nat.zero_le _)

end Rule30.ClockAlarm
