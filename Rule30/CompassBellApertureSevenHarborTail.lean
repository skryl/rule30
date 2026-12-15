import Rule30.CompassBellApertureSevenHarborWait

/-!
The period-15 clock has a spatial skew of 143 cells in seven
ticks. Two skews restore the same fixed western tail after a
single arbitrary boundary command.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor

def Follows (y : Rail) (d : Nat) := ∀ i,5≤i → y (d+i)=rail 0 i

variable {y : Rail} {d : Nat}

private theorem reset (h : Follows y d) (p : Pair) (i : Nat) :
    pairs y p (d+5+i)=pairs (fun j => rail 0 (5+j)) (pairs y p (d+5)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,pairs,pairs,ih,Nat.add_assoc d 5 i,h _ (by omega)]

private theorem match14 (h : Follows y d) (p : Pair) (i : Nat) (u : 15≤i) :
    pairs y p (d+i)=field 14 i := by
  induction u with
  | refl =>
    have f : ∀ z : Pair,pairs (fun j => rail 0 (5+j)) z 10=field 14 15 := by
      intro ⟨a,b⟩;cases a <;> cases b <;> decide +kernel
    rw [show d+15=d+5+10 by omega,reset h]
    exact f _
  | @step i k ih =>
    rw [Nat.add_succ,pairs,ih,h _ (Nat.le_trans (show 5≤15 by decide) k),backward 14 i,period 0]

theorem Follows.shove (h : Follows y d) (c : Bool) : Follows (Control.shove y c) (d+286) := by
  intro i u
  rw [Control.shove,show d+286+i=d+(i+143+143) by omega,match14 h _ _ (by omega),
    skew 7 _ (by omega),skew 0 _ u]
  rfl

theorem Follows.coast (h : Follows y d) (n : Nat) : Follows (Harbor.coast n y) (d+286*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Harbor.coast,Nat.mul_succ,←Nat.add_assoc]
    exact ih.shove _

theorem follows (b : Bool) (n : Nat) :
    Follows (coast n (backing b)) (286*(n+9)) := by
  have a : Follows (rail 0) 0 := by intro i _;rw [Nat.zero_add]
  rw [show 286*(n+9)=0+286*8+286+286*n by omega]
  exact (((a.coast 8).shove b).coast n)

end Rule30.Watched.Control.Seven.Edge.Harbor
