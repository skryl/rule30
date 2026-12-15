import Rule30.ForwardLoomBalanceStrip
import Rule30.ForwardLoomEscortWest

/-! Keep the same cold stripe and independent pin as Scale.
Only the lower inverse changes. -/
namespace Rule30.ForwardLoom.Balance
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile Weave
open HiddenTile.Restart (under)
open Scale (wire stop pin detector)
open Escort (clockPair)

def board (x : Row) (w : Script) (k : Nat) : Row := fun i =>
  if i< -↑(stop w k) then under (clockPair w k) 612 (stop w k+612) back i
  else place x (Scale.start w) (wire w k) i

def Setup (x : Row) (w : Script) (k : Nat) :=
  Loaded x (Scale.start w) (wire w k) ∧
    ∀i< -↑(stop w k),x i=under (clockPair w k) 612 (stop w k+612) back i

theorem ready (x : Row) (w : Script) (k : Nat) : Setup (board x w k) w k := by
  have g := Scale.geometry w k
  have h := loaded x (Scale.start w) (wire w k)
  constructor
  · constructor
    · apply Scale.congruent h.1
      intro i l _
      rw [board,if_neg (by omega)]
    intro i hi
    rw [board,if_neg (by omega)]
    exact h.2 i hi
  intro i hi
  rw [board,if_pos hi]

theorem above (x : Row) (w : Script) (k : Nat) {i : Int} (e : pin w≤i) :
    board x w k i=x i := by
  have := Scale.origin w
  unfold pin at e
  rw [board,if_neg (by omega),upper _ _ _ e]

theorem below (x y : Row) (w : Script) (k : Nat) {i : Int} (e : i<pin w) :
    board x w k i=board y w k i := by
  unfold board
  rw [Weave.separate x y _ _ e]

theorem underBase {x : Row} {b p j : Int} (h : Base x b p) (e : b+2≤j)
    (c : Nat → Nat) (d : Nat) : Base (under c j d x) (b-32*↑d) (p-71*↑d) := by
  induction d generalizing c with
  | zero =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    intro i hi
    rw [under,Restart.rewind,show j-↑(j-↑(0:Nat)-i-1).toNat-1=i by omega,h _ hi]
  | succ d ih =>
    rw [show b-32*↑(d+1)=b-32*↑d-32 by omega,
      show p-71*↑(d+1)=p-71*↑d-71 by omega]
    apply Back.prior
    intro i hi
    rw [Siren.one _ _ _ _ _ (by omega)]
    exact ih (Siren.later c) i hi

theorem fixed : Base back (-20401) (-45138) := by
  have f : Base west (-49) 18 := by
    intro i l
    rw [west,Escort.target,if_pos (by omega)]
    congr 1
    omega
  have g : Base finalRow (-817) (-1686) := by
    intro i l
    rw [finalRow,if_pos (by omega)]
    exact underBase (j:=-40) f (by decide) Scale.evolve 24 i l
  intro i l
  rw [back,if_pos (by omega)]
  exact underBase (j:=0) g (by decide) (fun _ => 1) 612 i l

def border (w : Script) (k : Nat) : Int := -20401-32*↑(stop w k+612)
def phase0 (w : Script) (k : Nat) : Int := -45138-71*↑(stop w k+612)

theorem base (x : Row) (w : Script) (k : Nat) :
    Base (board x w k) (border w k) (phase0 w k) := by
  intro i l
  rw [board,if_pos (by unfold border at l;omega)]
  exact underBase (j:=612) fixed (by decide) (clockPair w k) _ i l

end Rule30.ForwardLoom.Balance
