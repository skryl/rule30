import Rule30.HiddenTileHollySerialPrefix

/-! The finite and infinite rows agree pointwise throughout
a complete spacetime cone, including the terminal launch. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

open Fir (view)
open Direct (raw commands)
open Rotor.Front.Pair.Compass (bit)

variable {f : Feed} {n k t : Nat} {i : Value} {j : Int}

theorem sameLaunch (m : Map) (y : Row) (l : j<0) (u : -53932≤j) :
    Launch low j=turn m y j := by
  rw [turn,issue,Launch,Launch]
  apply batchSame send outgoing l
  intro z a _
  change j+19*↑(25:Nat)≤z at a
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro s p _
    rw [view,view,arm,if_neg (by unfold rail;omega)]
  rfl

theorem sameTape (f : Feed) (n k : Nat) (l : j<0) (u : -53932-69537*↑n≤j) :
    tape (segment f k n) j=supply f k j := by
  induction n generalizing k j with
  | zero =>
    rw [segment,tape,installed f k j l]
    exact sameLaunch _ _ l (by omega)
  | succ n ih =>
    rw [segment,tape,installed f k j l]
    apply turnSame _ l
    intro q a b
    exact ih _ b (by omega)

def reach (n : Nat) : Int := -54088-69537*↑n

theorem sameRow (f : Feed) (n : Nat) (i : Value) (l : reach n≤j) :
    row f n i j=Direct.row f i j := by
  rw [row,Direct.row]
  split
  · rw [line,Direct.program]
    apply batchSame commands Direct.safe (by omega)
    intro k a b
    rw [show commands.length=12 by decide] at a
    exact sameTape _ _ _ b (by unfold reach at l;omega)
  rfl

theorem sameCone (f : Feed) (n : Nat) (i : Value) (l : reach n≤j-↑t) :
    run (row f n i) t j=run (Direct.row f i) t j := by
  apply light_cone
  intro k a _
  exact sameRow _ _ _ (by omega)

def widthPins (n : Nat) := (84-left (Direct.date n)).toNat
abbrev Source := Input → Feed
def install (g : Source) (m : Input → Nat) (i : Start) :=
  plate (fun w => left (Direct.date (m w))) (fun w => widthPins (m w))
    (fun w => row (g w) (m w) (i w))

theorem widthPins.bound (n : Nat) : widthPins n≤12482+709278*n := by
  unfold widthPins left Direct.date anchor period
  omega

theorem install.size (g : Source) (m : Input → Nat) (i : Start) (w : Input) :
    ((install g m i).data w).length≤12482+709278*m w := by
  rw [install,plate,List.length_ofFn]
  exact widthPins.bound _

theorem row.east (f : Feed) (n : Nat) (i : Value) (a : 84≤j) : row f n i j=false := by
  rw [row,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le ((by decide : ∀i,raw i<2^12) i)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem plate.pinned (L : Input → Int) (N : Input → Nat) (z : Input → Row)
    (w : Input) (a : N w=(84-L w).toNat) (b : ∀k : Nat,z w (L w-1-↑k)=bit (-↑k))
    (c : ∀j,84≤j → z w j=false) : (plate L N z).row w=z w := by
  funext j
  rw [Encoding.row]
  simp only [plate,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [west.read,←b,show L w-1-↑(L w-j-1).toNat=j by omega]
  split
  · rw [show L w+↑(j-L w).toNat=j by omega]
  rw [c _ (by omega)]
  simp [east,Period.read]

theorem install.row (g : Source) (m : Input → Nat) (i : Start) (w : Input) :
    (install g m i).row w=Serial.row (g w) (m w) (i w) :=
  plate.pinned (fun w => left (Direct.date (m w))) (fun w => widthPins (m w))
    (fun w => Serial.row (g w) (m w) (i w)) w rfl (mounted _ _ _).exterior
      (fun _ h => Serial.row.east _ _ _ h)

theorem install.loaded (g : Source) (m : Input → Nat) (i : Start) (w : Input) :
    Pins ((install g m i).row w) (g w) (m w) (i w) := by
  rw [install.row]
  exact mounted _ _ _

end Rule30.HiddenTile.Holly.Home.Serial
