import Rule30.CompassBellPortCursor

/-!
Every tick is covered, including the motion across addresses and
the returns on a drained tape. The support bound is used only by
the observer. It expands with the light cone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

def calibration (B : Nat) (x : Row) :=
  let y := query B x
  tag y.1 y.2

def contact (B : Nat) (x : Row) (t : Nat) :=
  alarm (calibration B x) (position B x t) (frame x t)

variable (p : Target) (w : Word)

theorem covering (t : Nat) :
    ∃ j i, t=tick p w j+i ∧ i<(move p j (steps p w j)).stop := by
  induction t with
  | zero => exact ⟨0,0,rfl,duration ..⟩
  | succ t ih =>
    obtain ⟨j,i,rfl,h⟩ := ih
    by_cases v : i+1<(move p j (steps p w j)).stop
    · exact ⟨j,i+1,by omega,v⟩
    refine ⟨j+1,0,?_,duration ..⟩
    rw [tick]
    omega

theorem every (j i : Nat) (h : i≤(move p j (steps p w j)).stop) :
    position (limit p w) (initial p w) (tick p w j+i)=(move p j (steps p w j)).atTick i := by
  rcases Nat.lt_or_eq_of_le h with l|rfl
  · exact visit p w j i l
  rw [←tick,finishAt,←Nat.add_zero (tick p w (j+1)),visit _ _ _ 0 (duration ..),beginAt]

def whereAt := position (limit p w) (initial p w)

theorem speed (t : Nat) :
    whereAt p w t≤whereAt p w (t+1)+1 ∧ whereAt p w (t+1)≤whereAt p w t+1 := by
  obtain ⟨j,i,rfl,h⟩ := covering p w t
  unfold whereAt
  rw [visit p w j i h,Nat.add_assoc,every p w j (i+1) h]
  exact Trip.smooth _ _

theorem unbounded (n : Nat) : ∃ t, whereAt p w t=n := by
  refine ⟨tick p w n+0,?_⟩
  rw [whereAt,visit _ _ _ 0 (duration ..),beginAt]

theorem calibrated : calibration (limit p w) (initial p w)=tag p w := by
  have a := length_bound (tag p w)
  rw [calibration,initial,encoded,reads p w _ (by unfold limit radius;omega)]

theorem reports (t : Nat) :
    contact (limit p w) (initial p w) t=true ↔
    Hit (whereAt p w t) (date p 0 w+t) := by
  rw [contact,calibrated,whereAt]
  have e : frame (initial p w) t=frame (master (tag p w)) (date p 0 w+t) := by
    rw [initial,encoded,Ruler.add]
  rw [e,read]

theorem exactTick (j i : Nat) (h : i<(move p j (steps p w j)).stop) :
    contact (limit p w) (initial p w) (tick p w j+i)=true ↔
      i=0 ∧ Bridge.marked p j (steps p w j) := by
  rw [reports,whereAt,visit _ _ _ _ h,←Nat.add_assoc,ages,noAlias _ _ _ h]

theorem continuous (t : Nat) :
    contact (limit p w) (initial p w) t=true ↔
      ∃ j, t=tick p w j ∧ Bridge.marked p j (steps p w j) := by
  constructor
  · obtain ⟨j,i,rfl,h⟩ := covering p w t
    rw [exactTick _ _ _ _ h]
    rintro ⟨rfl,m⟩
    exact ⟨j,rfl,m⟩
  rintro ⟨j,rfl,m⟩
  exact (exactTick p w j 0 (duration ..)).mpr ⟨rfl,m⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
