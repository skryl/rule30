import Rule30.ForwardLoomBobbinGearFrame

/-! The whole binary tape recurs with the same command phase.
The input can contain any finite number of independent cells. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear
open HiddenTile.Ivy.Fifo (Word line)

abbrev File := List Cell
def body (i : Index) (gap : Bool) (w : File) := w.flatMap (frame i gap)
def page (i : Index) (w : File) := body i false w ++ trailer i
def seed (w : File) := body 0 true w ++ trailer 0
def work (w : File) := (w.map (size false)).sum
def budget (gap : Bool) (w : File) := if gap then 15365*w.length else work w
def start (w : File) := 15365*w.length+7659
def period (w : File) := 4*work w + 30630
def atPage (x : Word) (w : File) (i : Index) (t : Nat) :=
  phase t=phi i ∧ line source x t=page i w

theorem bodyStep (i : Index) (gap : Bool) (w : File) :
    Part (phi i) (body i gap w) (phi i) (body (i+1) false w) := by
  induction w with
  | nil => exact Part.nil _
  | cons c w ih => exact (frameStep i gap c).join ih

theorem bodySize (i : Index) (gap : Bool) (w : File) :
    (body i gap w).length=budget gap w := by
  induction w with
  | nil => cases gap <;> rfl
  | cons c w ih =>
    rw [body,List.flatMap_cons,List.length_append,frameSize,←body,ih]
    cases gap
    · rfl
    simp only [size,budget,List.length_cons,↓reduceIte,Nat.mul_succ,Nat.add_comm]

theorem pageSize (i : Index) (w : File) :
    (page i w).length=work w+[7659,7698,7673,7600][i.val]! := by
  rw [page,List.length_append,bodySize,trailerSize]
  rfl

theorem first (w : File) : atPage (seed w) w 1 (start w) := by
  have a := ((bodyStep 0 true w).join (endStep 0)).whole
    (t:=0) (word:=seed w) rfl rfl
  rw [Nat.zero_add,List.length_append,bodySize,trailerSize] at a
  exact a

variable {x : Word} {w : File} {i : Index} {t : Nat}

theorem turn (h : atPage x w i t) :
    atPage x w (i+1) (t+work w+[7659,7698,7673,7600][i.val]!) := by
  have a := ((bodyStep i false w).join (endStep i)).whole h.1 h.2
  rw [←page,pageSize,←Nat.add_assoc] at a
  exact a

theorem home (h : atPage x w 1 t) :
    atPage x w 0 (t+3*work w+22971) := by
  have a : atPage x w 0 (t+work w+7698+work w+7673+work w+7600) :=
    turn (turn (turn h))
  rwa [show t+work w+7698+work w+7673+work w+7600=t+3*work w+22971 by omega] at a

theorem cycle (h : atPage x w 1 t) (k : Nat) :
    atPage x w 1 (t+period w*k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    have a : atPage x w 1 (t+period w*k+3*work w+22971+work w+7659) :=
      turn (home ih)
    rw [Nat.mul_succ]
    unfold period at *
    rwa [show t+(4*work w+30630)*k+3*work w+22971+work w+7659=
      t+((4*work w+30630)*k+(4*work w+30630)) by omega] at a

theorem runs (w : File) (k : Nat) :
    atPage (seed w) w 1 (start w+period w*k) := cycle (first w) k

theorem live (w : File) (t : Nat) : line source (seed w) t ≠ [] := by
  intro h
  have a := (runs w t).2
  have e : t ≤ start w+period w*t := by
    have g : 0<period w := by unfold period; omega
    have := Nat.mul_le_mul_right t g
    omega
  have f := blank _ _ (start w+period w*t-t) h
  rw [Nat.add_sub_of_le e,a] at f
  have y := pageSize 1 w
  rw [f] at y
  have : 0=work w+7698 := y
  omega

abbrev Pairs := List (Bool × Bool)
def regular (z : Pairs) := z.map fun (a,b) => standard a b

theorem same (z : Pairs) : work (regular z)=15360*z.length := by
  induction z with
  | nil => rfl
  | cons c z ih =>
    simp only [regular,work,List.map_cons,List.sum_cons,supply,List.length_cons,Nat.mul_succ] at *
    omega

theorem lengths (z : Pairs) :
    start (regular z)=15365*z.length+7659 ∧
    period (regular z)=61440*z.length+30630 := by
  constructor
  · simp only [start,regular,List.length_map]
  rw [period,same,←Nat.mul_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Gear
