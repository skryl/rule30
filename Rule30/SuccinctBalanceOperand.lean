import Rule30.SuccinctBalanceCarry
import Rule30.SuccinctBalanceHalf

/-! A full adder with two compact tables and one independent carry.
Only two initial sites change. Their locations use the address and
the record number. Neither table affects the new bits. -/
namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot
open Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 3100000
attribute [local irreducible] Rule30.run

def rank (a : List Bool) := 26*(2^a.length-1)+value a
def place (a : List Bool) (j : Nat) := 16098+29332*(rank a+j)
def date (a : List Bool) (j : Nat) := 11762+29332*rank a+21618*j

def extra (v u : Word) (a : List Bool) (j d : Nat) :=
  Quad.Pins.print (board v u a true) (place a j) (date a j) d

theorem costRank (a : List Bool) : count (address a).expand=rank a := by
  have h := width a
  rw [count,Word.length,weighted,show (address a).width=2^a.length-1 by omega,rank]

theorem extraRow (v u : Word) (a : List Bool) (j d : Nat) :
    extra v u a j d=Quad.Pins.board (pair (pad v (address a)) (pad u (address a)))
      (address a).expand j d := by
  rw [extra,board,exactRow,Quad.Pins.board,Quad.visit,Quad.location,costRank]
  rfl

theorem withDigit (v u : Word) (a : List Bool) (j d : Nat) (h : d<4) :
    Quad.Pins.read (run (extra v u a j d) (date a j+38)) (-4304-7714*↑j)=
      ((v.bit (value a+j)).toNat+(u.bit (value a+j)).toNat+1+d)%4 := by
  have g := Quad.Pins.physical (pair (pad v (address a)) (pad u (address a)))
    (address a).expand j h
  simp only [pair,addressAt] at g
  rw [costRank] at g
  rw [extraRow,show date a j+38=11800+29332*rank a+21618*j by unfold date;omega]
  exact g

theorem full (v u : Word) (a : List Bool) (j : Nat) (c : Bool) :
    Quad.Pins.read (run (extra v u a j (Quad.Pins.carryIn c)) (date a j+38)) (-4304-7714*↑j)=
      (v.bit (value a+j)).toNat+(u.bit (value a+j)).toNat+c.toNat := by
  rw [withDigit _ _ _ _ _ (by cases c <;> decide)]
  cases v.bit (value a+j) <;> cases u.bit (value a+j) <;> cases c <;> decide

theorem begins (v u : Word) (a : List Bool) (j d : Nat) :
    Tile.first (extra v u a j d) (1025+29332*rank a) := by
  have h := (firstAt v u a true (1025+29332*rank a)).mpr ⟨rfl,rfl⟩
  have e (i : Nat) (l : i≤1025+29332*rank a) :
      Tile.fires (run (extra v u a j d) i) ↔ Tile.fires (run (board v u a true) i) := by
    have g (r : Nat) (f : r<12) :
        run (extra v u a j d) i (-469-↑r)=run (board v u a true) i (-469-↑r) := by
      have y := Ruler.same (Quad.Pins.east (board v u a true) (place a j) (date a j) d)
        i (-469-↑r-↑i) (by unfold place;omega)
      rw [Ruler.frame,Ruler.frame,show (-469-↑r-↑i: Int)+↑i= -469-↑r by omega] at y
      exact y
    constructor
    · intro b r f;rw [←g _ f];exact b _ f
    intro b r f;rw [g _ f];exact b _ f
  exact ⟨(e _ (Nat.le_refl _)).mpr h.1,fun i l q => h.2 i l ((e i (by omega)).mp q)⟩

end Rule30.Succinct.Charge.Double
