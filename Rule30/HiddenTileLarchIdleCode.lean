import Rule30.HiddenTileLarchPulse

/-! Direct construction of the receiver alone. It takes two fixed
inverse passes and a spatially periodic extension. In particular
there is no need to build any part of a distant transmitter. -/
namespace Rule30.HiddenTile.Larch
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock)

def border (t : Nat) := Birch.pair (base t (-1)) (base t 0)
def init := Restart.under border 12964 12965 (view pending (-12965))
def empty (w : Nat) : Row := fun i => if i< -1 then
    if i< -↑w then false else init i
  else stock 84 i

theorem init.fixed (w : Nat) : Fixed (fun i => if i< -1 then init i else stock 84 i) w := by
  let x : Row := fun i => if i< -1 then init i else stock 84 i
  have e : ∀i≥ -1,x i=stock 84 i := fun _ h => if_neg (by omega)
  have high (t : Nat) (i : Int) (l : -1≤i) : frame x t i=base t i :=
    (Ruler.same e t i l).trans
      (congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase _ _) i)
  refine ⟨fun _ _ _ l _ => high _ _ l,?_⟩
  have a (r : Nat) (_ : r<12965) :
      Strip (frame x (0+r)) (12964-↑(12965:Nat)-↑(0:Nat)) 2 (border r) := by
    rw [Nat.zero_add,show (12964:Int)-↑(12965:Nat)-↑(0:Nat)= -1 by omega]
    intro i l
    rw [high _ _ (by omega),border]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
    rw [show (-1:Int)+↑(1:Nat)=0 by omega]
    exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
  have q := Restart.realized (t:=0) (x:=x) (y:=view pending (-12965))
    (j:=12964) (d:=12965) (c:=border) (fun _ l => if_pos (by omega)) a
  intro i _ u
  change frame x 12965 i=_
  rw [frame,←Nat.zero_add 12965,q _ (by omega),view,
    show (-12965:Int)+(i+↑(0+12965:Nat))=i by omega]

theorem empty.eq {w : Nat} (a : 2≤w) : empty w=idle w := by
  funext i
  by_cases h : i< -1
  · rw [empty,if_pos h]
    split
    · exact (idle.west _ (by omega) (by assumption)).symm
    have g := (init.fixed w).same (fixed a 0 false) i (by omega) (by omega)
    rw [idle,if_pos h,←g,if_pos h]
  rw [empty,idle,if_neg h,if_neg h]

end Rule30.HiddenTile.Larch
