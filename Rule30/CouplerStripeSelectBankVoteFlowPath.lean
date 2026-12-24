import Rule30.CouplerStripeSelectBankVoteFlowChain

/-! There is no counter in the cursor rule. In physical
coordinates it moves one site east when the adjacent eastern cell
is high, and stays at the current site when that cell is low. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

def cursor (x : Row) (i : Int) (t : Nat) : Nat → Int
  | 0 => i
  | v+1 =>
    let r := cursor x i t v
    if right x (t+v) (r+1) then r else r-1

def position (x : Row) (i : Int) (t v : Nat) := cursor x i t v+↑(t+v:Nat)

theorem localStep (x : Row) (i : Int) (t v : Nat) :
    position x i t (v+1)=
      if Rule30.run x (t+v) (position x i t v+1) then position x i t v+1 else position x i t v := by
  have e : Rule30.run x (t+v) (position x i t v+1)=right x (t+v) (cursor x i t v+1) := by
    rw [position,right]
    congr 1
    omega
  rw [e,position,cursor,position]
  split <;> omega

variable {x : Row} {i j r : Int} {t u d : Nat}

theorem waitPath (e : cursor x i t u=r) (g : First x r (t+u) d)
    (v : Nat) (l : v≤d) : cursor x i t (u+v)=r := by
  induction v with
  | zero => exact e
  | succ v ih =>
    rw [←Nat.add_assoc,cursor]
    rw [ih (by omega),←Nat.add_assoc,g.waiting v (by omega),if_pos rfl]

theorem commitPath (e : cursor x i t u=r) (g : First x r (t+u) d) :
    cursor x i t (u+d+1)=r-1 := by
  rw [cursor]
  rw [waitPath e g d (Nat.le_refl _),←Nat.add_assoc,g.openAt]
  rfl

theorem afterStart (x : Row) (j i : Int) (t n : Nat) : t≤date x j i t n := by
  induction n with
  | zero => rw [date];omega
  | succ n ih => have := increasing x j i t n;omega

theorem tracks (h : Beacon x j) (l : i+1<j) (t n : Nat) :
    cursor x i t (date x j i t n-t)=site i n := by
  induction n with
  | zero => simp [date,cursor,site]
  | succ n ih =>
    have y := (issued h l t n).toFirst
    have z := afterStart x j i t n
    have g : First x (site i n) (t+(date x j i t n-t)) (pause x j i t n) := by
      rw [Nat.add_sub_of_le z]
      exact y
    rw [nextDate,nextSite,endAt,
      show date x j i t n+pause x j i t n+1-t=date x j i t n-t+pause x j i t n+1 by omega]
    exact commitPath ih g

end Rule30.WriteChain.Select.Bank.Vote.Flow
