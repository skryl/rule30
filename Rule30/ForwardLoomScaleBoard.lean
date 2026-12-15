import Rule30.ForwardLoomScaleCross

/-! The installation keeps the input ray and everything above it.
The same interface applies after an arbitrary earlier computation. -/
namespace Rule30.ForwardLoom.Scale
open Weave

def pin (w : Script) := start w+957

def board (x : Row) (w : Script) (k : Nat) : Row := fun i =>
  if i< -↑(stop w k) then
    rewind (17+offset (wire w k)) (stop w k) (-↑(stop w k)-i-1).toNat
  else place x (start w) (wire w k) i

def Ready (x : Row) (w : Script) (k : Nat) :=
  Loaded x (start w) (wire w k) ∧ Lower x (17+offset (wire w k)) (stop w k)

theorem ready (x : Row) (w : Script) (k : Nat) : Ready (board x w k) w k := by
  have g := geometry w k
  have h := loaded x (start w) (wire w k)
  constructor
  · constructor
    · apply congruent h.1
      intro i l _
      rw [board,if_neg (by omega)]
    intro i hi
    rw [board,if_neg (by omega)]
    exact h.2 i hi
  intro i
  rw [board,if_pos (by omega)]
  congr 1
  omega

theorem above (x : Row) (w : Script) (k : Nat) {i : Int} (e : pin w≤i) :
    board x w k i=x i := by
  have := origin w
  unfold pin at e
  rw [board,if_neg (by omega),upper _ _ _ e]

theorem separate (x y : Row) (w : Script) (k : Nat) {i : Int} (e : i<pin w) :
    board x w k i=board y w k i := by
  unfold board
  rw [Weave.separate x y _ _ e]

theorem west (x : Row) (w : Script) (k : Nat) {i : Int} (e : i< -4*↑(stop w k)) :
    board x w k i=decide (i%2=0) := by
  rw [board,if_pos (by omega),tail _ _ _ (by omega),decide_eq_decide]
  omega

variable {w : Script} {k : Nat} {x : Row} {s : Bool}

theorem Ready.result (h : Ready x w k) (v : x (pin w)=s) :
    detector.eventually x ↔ score w s<k := by
  constructor
  · intro g
    apply Nat.lt_of_not_ge
    intro e
    exact silent h.1 v h.2 (geometry w k) (origin w) (bound _ _ _ (by omega)) g
  intro e
  exact ⟨_,positive h.1 v e⟩

theorem exact (x : Row) (w : Script) (k : Nat) :
    detector.eventually (board x w k) ↔ score w (x (pin w))<k :=
  (ready x w k).result (above x w k (Int.le_refl _))

theorem turn (x : Row) (w : Script) (k : Nat) :
    detector.eventually (edit (board x w k) (start w)) ↔
      score w (!(x (pin w)))<k := by
  have e : edit (board x w k) (start w)=board (edit x (start w)) w k := by
    funext i
    by_cases h : i<pin w
    · rw [edit,if_neg (by unfold pin at h;omega),separate x (edit x (start w)) w k h]
    rw [edit,above _ _ _ (by omega),above _ _ _ (by omega),edit]
  rw [e,exact,edit,pin,if_pos rfl]

end Rule30.ForwardLoom.Scale
