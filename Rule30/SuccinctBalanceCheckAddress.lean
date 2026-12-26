import Rule30.SuccinctBalanceCheckPins

/-! Each starting cell depends on at most one input bit, even with an arbitrarily long moving instruction list. -/
namespace Rule30.Succinct.Charge.Check.Switching
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge hiding phase
open WriteChain.Select.Bank.Vote.East.Ruler.Program hiding start same
open Drive.Return hiding start
open Rule30.Plan.Packed (pack pack_bit)
attribute [local irreducible] Drive.cell
open Selector (Machine)
set_option maxRecDepth 10000
namespace Router.Scroll
open Selector
open Rule30.Complexity.Stride
open Rings.Pilot.Route.Runner.Product (Pairs dot)

open LampStop.Carrier29 hiding start
open Rule30.RingScan.Carry
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rings.Pilot.Route hiding right
open Runner
open Dial.FourBit.Port
open ForwardLoom.Bobbin.Relay.Shadow.Control (drop)
set_option maxHeartbeats 7200000


/-- The input address used by an individual physical site, computed
from the lengths and site before any of the inputs are present. -/
inductive Address
  | population (j : Nat)
  | left (j : Nat)
  | right (j : Nat)

def Address.read (w : List Bool) (v : Pairs) : Address → Option Bool
  | .population j => w[j]?
  | .left j => v[j]?.map Prod.fst
  | .right j => v[j]?.map Prod.snd

def westPin (i : Nat) : Address :=
  let k := i-2838
  if k%3533<1526 then .left (k/3533) else .right (k/3533)

def pin (m : Nat) (i : Int) : Address :=
  if i≤ -2 then westPin (-i-2).toNat
  else .population ((-2-(i-↑(715*span m:Nat))).toNat/715)

theorem matchWest (w u : List Bool) (v z : Pairs) (i : Nat)
    (h : Address.read w v (westPin i)=Address.read u z (westPin i)) :
    Separate v z i := by
  unfold westPin at h
  dsimp only at h
  constructor
  · intro j a b
    rw [if_pos (by omega),show (i-2838)/3533=j by omega] at h
    exact h
  intro j a b
  rw [if_neg (by omega),show (i-2838)/3533=j by omega] at h
  exact h

theorem matchEast (w u : List Bool) (p i : Nat)
    (e : w.length=u.length) (h : w[i/715]?=u[i/715]?) :
    LampStop.Carrier29.cells w p i=LampStop.Carrier29.cells u p i := by
  induction w generalizing u p i with
  | nil => have := List.length_eq_zero_iff.mp e.symm;subst u;rfl
  | cons a w ih =>
    cases u with
    | nil => simp at e
    | cons b u =>
      rw [LampStop.Carrier29.cells,LampStop.Carrier29.cells]
      by_cases g : i<715
      · rw [show i/715=0 by omega] at h
        simp at h
        rw [if_pos g,if_pos g,h]
      rw [if_neg g,if_neg g]
      rw [show i/715=(i-715)/715+1 by omega] at h
      exact ih _ _ _ (by simpa using e) (by simpa using h)

theorem matchSlots (w u : List Bool) (j : Nat)
    (e : w.length=u.length) (h : w[j]?=u[j]?) : (slots w)[j]?=(slots u)[j]? := by
  unfold slots
  by_cases l : j<w.length
  · rw [List.getElem?_append_left l,List.getElem?_append_left (by omega),h]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),e]

theorem single (w u : List Bool) (v z : Pairs) (ops : List Relay.Table) (i : Int)
    (d : w.length=u.length) (e : v.length=z.length)
    (h : Address.read w v (pin w.length i)=Address.read u z (pin w.length i)) :
    seed w v ops i=seed u z ops i := by
  rw [seed,seed,board,board,base,base,e]
  split
  · rfl
  simp only [Scroll.line,Wall.startFrom,(size w).1,(size u).1,d]
  by_cases g : i≤ -2
  · rw [if_pos g,if_pos g]
    rw [pin,if_pos g] at h
    exact isolate _ _ _ _ _ e (matchWest w u v z _ h)
  rw [if_neg g,if_neg g,LampStop.Carrier29.board,LampStop.Carrier29.board]
  rw [pin,if_neg g,d] at h
  split
  · rfl
  apply matchEast
  · rw [(size w).1,(size u).1,d]
  exact matchSlots _ _ _ d h

end Router.Scroll

end Rule30.Succinct.Charge.Check.Switching
