import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteMux

/-! A balanced record opens with p, supplies the pairs q,!q,
then closes with !p. Its width and total lag depend on the chosen
capacity only. Unused operands are zero. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus

open Tile (Cells)

abbrev Command := Bool × List Bool
abbrev Bank := List Command
def data (c : Command) (i : Nat) := c.2.getD i false
def span (d : Nat) := 2*(d+1)
def literal (d : Nat) (c : Command) (j : Nat) : Bool :=
  if j=0 then c.1 else if j=2*d+1 then !c.1 else pair (data c) (j-1)
def cells (d : Nat) (u : Bank) : Cells := fun i =>
  match u[i/span d]? with
  | none => true
  | some c => literal d c (i%span d)

variable {u : Bank} {j d i : Nat} {v : Cells}

theorem inside (h : j<u.length) (l : i<span d) :
    cells d u (span d*j+i)=literal d u[j] i := by
  have e : (span d*j+i)/span d=j := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]
  rw [cells,e,List.getElem?_eq_getElem h,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem header (d : Nat) (h : j<u.length) : cells d u (span d*j)=u[j].1 := by
  have q := inside (d:=d) (i:=0) h (by unfold span;omega)
  rw [Nat.add_zero] at q
  exact q

theorem closing (d : Nat) (h : j<u.length) :
    cells d u (span d*j+(2*d+1))=(!u[j].1) := by
  rw [inside h (by unfold span;omega)]
  simp [literal]

theorem operand (h : j<u.length) (l : i<d) :
    Tile.suffix (cells d u) (span d*j) (2*i)=data u[j] i ∧
    Tile.suffix (cells d u) (span d*j) (2*i+1)=(!data u[j] i) := by
  rw [Tile.suffix,Tile.suffix,Nat.add_assoc,Nat.add_assoc,
    inside h (by unfold span;omega),inside h (by unfold span;omega)]
  simp only [literal,if_neg (show 1+2*i≠0 by omega),
    if_neg (show 1+(2*i+1)≠0 by omega),if_neg (show 1+2*i≠2*d+1 by omega),
    if_neg (show 1+(2*i+1)≠2*d+1 by omega),Nat.add_sub_cancel_left,
    pair_left,pair_right,and_self]

theorem pairs (h : j<u.length) (l : i≤d) :
    Tile.lag (Tile.suffix (cells d u) (span d*j)) (2*i)=183*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := operand h (show i<d by omega)
    rw [Nat.mul_succ 2,Tile.lag,Tile.lag,ih (by omega),a,b,Tile.cost,Tile.cost]
    cases data u[j] i <;> simp <;> omega

theorem lagAfter (v : Cells) (j i : Nat) :
    Tile.lag v (j+1+i)=Tile.lag v j+Tile.cost (v j)+Tile.lag (Tile.suffix v j) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,Tile.lag,ih,Tile.lag,Tile.suffix,Nat.add_assoc]

theorem balanced (d : Nat) (h : j≤u.length) :
    Tile.lag (cells d u) (span d*j)=183*(d+1)*j := by
  induction j with
  | zero => simp [Tile.lag]
  | succ j ih =>
    have l : j<u.length := by omega
    rw [Nat.mul_succ, show span d*j+span d=span d*j+1+2*d+1 by unfold span;omega,
      Tile.lag,lagAfter,ih (by omega),header d l,
      show span d*j+1+2*d=span d*j+(2*d+1) by omega,closing d l,
      pairs l (Nat.le_refl d),Tile.cost,Tile.cost,Nat.mul_succ (183*(d+1))]
    cases u[j].1 <;> simp <;> omega

theorem price (d : Nat) (h : j≤u.length) :
    Tile.address (cells d u) (span d*j)=75*(d+1)*j := by
  have z := Tile.balance (cells d u) (span d*j)
  rw [balanced d h,Nat.mul_assoc 183,
    show span d*j=2*((d+1)*j) by rw [span,Nat.mul_assoc]] at z
  rw [Nat.mul_assoc 75,show span d*j=2*((d+1)*j) by rw [span,Nat.mul_assoc]]
  omega

theorem beyond (l : span d*u.length≤i) : cells d u i=true := by
  have e : u.length≤i/span d := by
    rw [Nat.le_div_iff_mul_le (by unfold span;omega),Nat.mul_comm]
    exact l
  rw [cells,List.getElem?_eq_none e]

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Bus
end Rule30.LampStop.Carrier29.Rim
