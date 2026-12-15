import Rule30.DoubleRelayJointProgram

/-!
A separate independent input layout. An edge encoding the quotient Y/4 shares
the row with literal low digits. Both opening X values have exactly
the same Y data and differ only at ray 3. The high part of Y here
comes from the moving edge. No tap-calibration claim is needed for
rows modified after launch.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
open Ruler

structure Edge (x : Row) (r : Nat) : Prop where
  one : x (-r)=true
  west : ∀ j< -(r:Int), x j=false

variable {x : Row} {r : Nat}

theorem Edge.tick (h : Edge x r) : Edge (frame x 1) (r+2) := by
  have g (j : Int) : frame x 1 j=localRule (x j) (x (j+1)) (x (j+2)) := by
    change localRule (x (j+1-1)) (x (j+1)) (x (j+1+1))=_
    rw [Int.add_sub_cancel,show j+1+1=j+2 by omega]
  constructor
  · rw [g,h.west _ (by omega),h.west _ (by omega),show -↑(r+2:Nat)+2= -(r:Int) by omega,h.one]
    rfl
  intro j hj
  rw [g,h.west _ (by omega),h.west _ (by omega),h.west _ (by omega)]
  rfl

theorem Edge.many (h : Edge x r) (t : Nat) : Edge (frame x t) (r+2*t) := by
  induction t with
  | zero => simpa [Ruler.origin] using h
  | succ t ih =>
    rw [Ruler.add,show r+2*(t+1)=r+2*t+2 by omega]
    exact ih.tick

theorem Code.blank {q a b : Bool} (h : Code x q a b) (j : Int) (hj : 20≤j) :
    x j=false := by
  rw [h _ (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show word q a b<2^22 by cases q <;> cases a <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem extent (q : Bool) (y : Nat) :
    Edge (start q y) (2*instant q y) ∧ ∀ j≥20, start q y j=false := by
  have s : Edge stock 0 := ⟨rfl,fun _ h => if_pos (by omega)⟩
  exact ⟨by simpa only [Nat.zero_add] using s.many (instant q y),(code q y).blank⟩

def amount (q : Bool) (n : Nat) :=
  n/2+if n%2=1 ∧ q=false then 1 else 0

theorem even (q : Bool) (y : Nat) : amount q (2*y)=y := by
  unfold amount;split <;> omega

theorem advance (q : Bool) (n : Nat) : amount (!q) (n+1)=amount q n+q.toNat := by
  cases q <;> simp [amount] <;> split <;> omega

/-- The edge narrows Y to four consecutive values. The two raw sites
supply its residue. Replacing either digit always gives a legal row. -/
structure Installed (x : Row) (q : Bool) (n y : Nat) : Prop where
  edge : Edge x (512*n+3)
  band : amount q n ≤ y ∧ y < amount q n+4
  body : Code x q (bit y) (bit (y/2))

def line (q : Bool) (y : Nat) : Row := fun j =>
  if -2≤j then (word q (bit y) (bit (y/2))).testBit (j+2).toNat
  else decide (j= -4096*↑(y/4:Nat)-3)

theorem prepared (q : Bool) (y : Nat) : Installed (line q y) q (2*(4*(y/4))) y := by
  constructor
  · constructor
    · rw [line,if_neg (by omega),decide_eq_true (by omega)]
    intro j hj
    rw [line,if_neg (by omega),decide_eq_false (by omega)]
  · rw [even];omega
  intro j hj
  exact if_pos hj

theorem oneSite (q : Bool) (y : Nat) : Recurrent.toggle (line q y) 3=line (!q) y := by
  funext j
  by_cases e : -2≤j
  · exact ((prepared q y).body.reversed j e).trans (if_pos e).symm
  simp only [Recurrent.toggle,if_neg (show j≠3 by omega),line,if_neg e]

variable {q : Bool} {m n y : Nat}

theorem Installed.step (h : Installed x q n y) :
    Installed (next x) (!q) (n+1) (y+q.toNat) := by
  constructor
  · rw [show 512*(n+1)+3=512*n+3+2*256 by omega]
    exact h.edge.many 256
  · rw [advance]
    have := h.band
    omega
  have v := h.body.step
  cases q
  · simpa only [Bool.toNat_false,Nat.add_zero,Bool.and_false,Bool.xor_false] using v
  simp only [Bool.toNat_true,(digits _).1,(digits _).2]
  simpa only [Bool.and_true,Bool.xor_true] using v

theorem Installed.reverse (h : Installed x q (2*m) y) :
    Installed (Recurrent.toggle x 3) (!q) (2*m) y := by
  constructor
  · constructor
    · rw [Recurrent.toggle,if_neg (by omega),h.edge.one]
    intro j hj
    rw [Recurrent.toggle,if_neg (by omega),h.edge.west _ hj]
  · have b := h.band
    rwa [even] at b ⊢
  exact h.body.reversed

theorem Installed.cycle (h : Installed x q (2*m) y) (k : Nat) :
    Installed (frame x (512*k)) q (2*(m+k)) (y+k) := by
  induction k with
  | zero => simpa [Ruler.origin] using h
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,pair,show 2*(m+(k+1))=2*(m+k)+1+1 by omega]
    have g := ih.step.step
    rw [Bool.not_not,show y+k+q.toNat+(!q).toNat=y+(k+1) by cases q <;> simp <;> omega] at g
    exact g

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine
