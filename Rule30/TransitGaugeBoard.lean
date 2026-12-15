import Rule30.TransitGaugeGate

/-!
Effective four-cell units. Count a is entirely to the west of the
station and count b entirely to the east. A separate literal input
sits between two spacers immediately beyond the east count.
-/
namespace Rule30.Transit.Gauge

def board (a b : Nat) (v : Bool) (z : Row) := seed (4*a) (4*b) (fun j =>
  if j=2+4*↑b then true else if j=3+4*↑b then v else
    if j=4+4*↑b then false else z j)

theorem board.holds (a b : Nat) (v : Bool) (z : Row) :
    Holds (board a b v z) (4*a) (4*b) := installed _ _ _

theorem board.left (a b c : Nat) (u v : Bool) (x y : Row) (j : Int) (h : j≤0) :
    board a b u x j=board a c v y j := by simp [board,seed,h]

theorem board.right (a c b : Nat) (v : Bool) (x : Row) (j : Int) (h : 0<j) :
    board a b v x j=board c b v x j := by simp [board,seed,show ¬j≤0 by omega]

theorem board.exterior (a b : Nat) (v : Bool) (x : Row) (i : Nat) :
    board a b v x (-2-4*↑a-↑i)=decide (i%2=1) ∧
    board a b v x (5+4*↑b+↑i)=x (5+4*↑b+↑i) := by
  constructor
  · rw [(board.holds a b v x).left _ (by omega),west]
    apply decide_eq_decide.mpr
    omega
  rw [board,seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]

theorem board.payload (a b : Nat) (v : Bool) (z : Row) :
    board a b v z (3+4*↑b)=v ∧ select (board a b v z) (4*b)=v := by
  have bit : board a b v z (3+4*↑b)=v := by
    rw [board,seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos rfl]
  have one : board a b v z (2+4*↑b)=true := by
    rw [board,seed,if_neg (by omega),if_neg (by omega),if_pos rfl]
  have zero : board a b v z (4+4*↑b)=false := by
    rw [board,seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos rfl]
  exact ⟨bit,by simp only [select,show (↑(4*b:Nat):Int)=4*↑b by omega,
    one,bit,zero,Bool.or_false,Bool.true_and]⟩

theorem physical (a b : Nat) (v : Bool) (z : Row) :
    let x := board a b v z
    (siren.eventually x ↔ a≠b) ∧ (order.eventually x ↔ b<a) ∧
    run x (4*b+2) 0=decide (b<a) ∧ run x (4*b+2) 1=decide (a≤b) ∧
    (b≤a → run x (4*b+2) 2=v) ∧ run x (4*b+3) 1=(!(decide (b<a) && v)) := by
  have h := board.holds a b v z
  obtain ⟨l,r⟩ := pair h
  have e := (board.payload a b v z).2
  refine ⟨h.detects.trans (by omega),order_detects h,l,r,?_,?_⟩
  · intro q
    rw [h.transmit (by omega),e,decide_eq_false (by omega),Bool.xor_false]
  rw [nand h,e]

/-- A separate diagnostic at the comparison output. Replacing just
the addressed neighbor can matter exactly in the active branch. -/
def replace (x : Row) (v : Bool) : Row := fun j => if j=2 then v else x j

theorem control {x : Row} {a b : Nat} (h : Holds x (4*a) (4*b)) (v : Bool) :
    step (replace (run x (4*b+2)) v) 1=(!(decide (b<a) && v)) := by
  obtain ⟨l,r⟩ := pair h
  change localRule (run x (4*b+2) 0) (run x (4*b+2) 1) v=_
  rw [l,r]
  by_cases g : b<a
  · simp [localRule,g,show ¬a≤b by omega]
  simp [localRule,g,show a≤b by omega]

end Rule30.Transit.Gauge
