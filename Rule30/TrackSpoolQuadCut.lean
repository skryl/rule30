import Rule30.TrackSpoolQuadHistoryRun

/-! Splitting the six-row transfer at an observed generation.
For the first diagnostic, the cut is at depth zero and the
probe five layers earlier. For the second, the cut is at depth
five and the probe one layer earlier. -/
namespace Rule30.TrackSpool.Quad.Cut
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross Column)
set_option Elab.async false
set_option maxHeartbeats 1200000

def firstRows (v : Bool) (c : Column) := if v then c.take 5 else []
def rows (v : Bool) (c : Column) := if v then c.drop 5 else c.take 5
def before (v : Bool) (c : Column) (w : Word) := (cross (firstRows v c) w).2
def hit (w : Word) (i : Nat) := w.modify i (!·)

theorem height (c : Column) (b : Bool) :
    (Cross.column c b).1.length=c.length := by
  induction c generalizing b with
  | nil => rfl
  | cons d c ih => simp only [Cross.column,List.length_cons,ih]

theorem stack (c : Column) (w : Word) : (cross c w).1.length=c.length := by
  induction w generalizing c with
  | nil => rfl
  | cons b bs ih => simp only [cross,ih,height]

theorem push (a b : Column) (x : Bool) :
    Cross.column (a++b) x=
      ((Cross.column a x).1 ++ (Cross.column b (Cross.column a x).2).1,
        (Cross.column b (Cross.column a x).2).2) := by
  induction a generalizing x with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append,Cross.column,ih]

theorem compose (a b : Column) (w : Word) :
    cross (a++b) w=
      ((cross a w).1 ++ (cross b (cross a w).2).1,(cross b (cross a w).2).2) := by
  induction w generalizing a b with
  | nil => rfl
  | cons x w ih => simp only [cross,push,ih]

theorem zero (w : Word) : cross [] w=([],w) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [cross,Cross.column,ih]

theorem drop (c : Column) (w : Word) :
    cross (c.drop 5) (cross (c.take 5) w).2=((cross c w).1.drop 5,(cross c w).2) := by
  have h := compose (c.take 5) (c.drop 5) w
  rw [List.take_append_drop] at h
  by_cases l : 5≤c.length
  · rw [h]
    dsimp only
    rw [List.drop_append_of_le_length (by rw [stack,List.length_take];omega),
      List.drop_eq_nil_of_le (show (cross (c.take 5) w).1.length≤5 by
        rw [stack,List.length_take];omega),List.nil_append]
  rw [List.drop_eq_nil_of_le (show c.length≤5 by omega),zero,
    List.drop_eq_nil_of_le (show (cross c w).1.length≤5 by rw [stack];omega),
    List.take_of_length_le (show c.length≤5 by omega)]

theorem take (c : Column) (w : Word) :
    (cross (c.take 5) w).1=(cross c w).1.take 5 := by
  have h := compose (c.take 5) (c.drop 5) w
  rw [List.take_append_drop] at h
  by_cases l : 5≤c.length
  · rw [h]
    dsimp only
    rw [List.take_append_of_le_length (by rw [stack,List.length_take];omega),
      List.take_of_length_le (show (cross (c.take 5) w).1.length≤5 by rw [stack,List.length_take];omega)]
  rw [List.take_of_length_le (by omega),List.take_of_length_le (by rw [stack];omega)]


theorem raw (c : Column) (w : Word) : before false c w=w := by
  rw [before,firstRows,if_neg Bool.false_ne_true,zero]

theorem projection {c d : Column} {w : Word} (v : Bool) (h : (cross c w).1=d) :
    (cross (rows v c) (before v c w)).1=rows v d := by
  cases v
  · rw [raw,rows,rows,if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,take,h]
  change (cross (c.drop 5) (cross (c.take 5) w).2).1=d.drop 5
  rw [drop,h]

theorem append {c d : Column} {w : Word} (v : Bool) (h : (cross c w).1=d) (u : Word) :
    before v c (w++u)=before v c w ++ before v d u := by
  cases v
  · rw [raw,raw,raw]
  simp only [before,firstRows,↓reduceIte,Cross.join,take,h]

theorem length (v : Bool) (c : Column) (w : Word) : (before v c w).length=w.length :=
  Cross.width _ _

theorem left (w u : Word) {i : Nat} (h : i<w.length) :
    hit (w++u) i=hit w i ++ u := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (b::·) (ih (by simpa using h))

theorem right (w u : Word) (i : Nat) :
    hit (w++u) (w.length+i)=w++hit u i := by
  induction w with
  | nil => rw [List.length_nil,Nat.zero_add];rfl
  | cons b w ih =>
    rw [List.length_cons,Nat.succ_add]
    exact congrArg (b::·) ih

end Rule30.TrackSpool.Quad.Cut
