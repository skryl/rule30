import Rule30.TwoRayFast

/-!
Carry sites on general finite rows. The only required calibration is
a ten-cell head of the single-marker orbit with an empty right side.
Every other distance is recovered from the row itself. A bound on
the finite support supplies fuel for all searches.
-/
namespace Rule30.Two.Ray.Field
open Arithmetic Ruler Transit.Front
open Transit.Post (marker ray rays)

structure Board where
  row : Row
  width : Nat

def Board.after (s : Board) (t : Nat) : Board :=
  ⟨frame s.row t,s.width+2*t⟩

def Board.change (s : Board) (i d : Nat) :=
  frame s.row (2^i) (14-d) != s.row (14-d)

def Board.tap (s : Board) (i : Nat) : Int :=
  14-↑(Fast.scan (s.change i) 0 (s.width+2*2^i))

def Board.read (s : Board) : Tape := fun i => s.row (s.tap i)

structure Calibrated (s : Board) : Prop where
  head : ∃ a, ∀ j≥5, s.row j=bank a j
  endAt : ∃ l, 14-(s.width : Int)≤l ∧ Center.Edge s.row l

variable {s : Board}

theorem Calibrated.after (h : Calibrated s) (t : Nat) : Calibrated (s.after t) := by
  obtain ⟨a,e⟩ := h.head
  obtain ⟨l,b,c⟩ := h.endAt
  constructor
  · refine ⟨a+t,?_⟩
    rw [bank,add]
    exact Ruler.same e _
  refine ⟨l-2*t,?_,?_,?_⟩
  · simp only [Board.after];omega
  · change run s.row t (l-2*t+t)=true
    rw [show l-2*↑t+↑t=l-↑t by omega]
    exact (c.after _).1
  intro j u
  exact (c.after t).2 (j+t) (by omega)

theorem Calibrated.high (h : Calibrated s) : s.row 14=true := by
  obtain ⟨a,e⟩ := h.head
  exact (e _ (by decide)).trans (Transit.Post.high a)

theorem Calibrated.empty (h : Calibrated s) (j : Int) (b : j>14) : s.row j=false := by
  obtain ⟨a,e⟩ := h.head
  exact (e _ (by omega)).trans (Transit.Post.empty _ _ b)

theorem Calibrated.rays (h : Calibrated s) : Rays s.row 1 s.tap := by
  intro i
  rw [Nat.one_mul]
  obtain ⟨l,b,c⟩ := h.endAt
  let k := Odometer.first (s.change i) (s.width+2*2^i)
  obtain ⟨le,low,last⟩ := Odometer.first_spec (s.change i) (s.width+2*2^i)
  let d := (14-l+2*↑(2^i:Nat)).toNat
  have m : l≤14 := Int.le_of_not_gt (fun r => Bool.noConfusion (c.1.symm.trans (h.empty _ r)))
  have p := Nat.two_pow_pos i
  have yes : s.change i d=true := by
    rw [Board.change,show 14-(d:Int)=l-2*↑(2^i:Nat) by unfold d;omega,
      frame,show l-2*↑(2^i:Nat)+↑(2^i:Nat)=l-↑(2^i:Nat) by omega,
      (c.after _).1,c.2 _ (by omega)]
    decide
  have atK : s.change i k=true := by
    by_cases a : d<k
    · have no : s.change i d=false := low _ a
      exact False.elim (by rw [yes] at no;contradiction)
    cases e : s.change i k with
    | true => rfl
    | false =>
      have atEnd : k=s.width+2*2^i := last e
      rw [show k=d by unfold d at *;omega,yes] at e
      contradiction
  rw [Board.tap,Fast.scan_eq]
  change Rightmost _ _ (14-k)
  constructor
  · exact bne_iff_ne.mp atK
  intro j r
  by_cases u : 14<j
  · exact ((h.after _).empty j u).trans (h.empty j u).symm
  have e : s.change i (14-j).toNat=false := low _ (show (14-j).toNat<k by omega)
  rw [Board.change,show 14-↑(14-j).toNat=j by omega] at e
  exact Classical.byContradiction (fun q => Bool.noConfusion (e.symm.trans (bne_iff_ne.mpr q)))

theorem Calibrated.stable (h : Calibrated s) (t : Nat) : (s.after t).tap=s.tap := by
  funext i
  apply Rightmost.unique ((h.after t).rays i)
  rw [Board.after]
  simp only [← Ruler.add]
  exact h.rays.shift i t

/-- As soon as a partial row contains the rightmost difference, the
remaining sites to its left have no effect on this address. -/
theorem Calibrated.agreement (h : Calibrated s) (a i : Nat)
    (e : ∀ j≥ray i, s.row j=bank a j) : s.tap i=ray i := by
  apply Rightmost.unique (h.rays i)
  have diff := Transit.Post.rays.shift i a
  have l := Ruler.same e (1*2^i)
  have m (j : Int) (b : ray i≤j) :
      frame s.row (1*2^i) j=bank (a+1*2^i) j := by
    rw [bank,add]
    exact l _ b
  constructor
  · rw [m _ (Int.le_refl _),e _ (Int.le_refl _)]
    exact diff.1
  intro j r
  rw [m _ (by omega),e _ (by omega)]
  exact diff.2 _ r

end Rule30.Two.Ray.Field
