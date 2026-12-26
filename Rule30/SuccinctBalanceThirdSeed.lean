import Rule30.SuccinctBalanceThirdBoard

/-! Three binary words determine the complete input to the stream.
All words end in zeros. A single initial coordinate consults at most
one bit of each input and a fixed finite lookup table. -/
namespace Rule30.Succinct.Charge.Trio
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
open Rings.Pilot.Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 3400

def triple (v u w : Word) : Triple.Plan := fun j => (v.bit j,u.bit j,w.bit j)
def plate (d : Triple.Input) := Wall.supplyAt 0 (Triple.feed (fun _ => d) 0)
def west (v u w : Word) (j : Nat) := plate (triple v u w (j/44713)) (j%1296677)
def raw (v u w : Word) (b : Bool) : Row := fun p =>
  if p≤ -2 then west v u w (-p-2).toNat else LampStop.Carrier29.board b [] p

theorem exactRow (v u w : Word) (b : Bool) :
    raw v u w b=Triple.row (triple v u w) b := by
  funext p
  rw [raw,Triple.row]
  split
  · exact (Triple.rawBit _ _).symm
  next e =>
    rw [Quad.row,if_neg e,Quad.length,List.length_nil]
    simp
    rfl

def records (v u w : Word) := max (max v.width u.width) w.width
def margin (v u w : Word) := 1296677*((records v u w+28)/29)
def start (v u w : Word) : Int := -1-↑(margin v u w)
def spanOf (v u w : Word) := margin v u w+20
def westSide := ring 1296677 (plate (false,false,false)) (by decide)
def seed (v u w : Word) (b : Bool) : Seed :=
  ⟨start v u w,.lit (List.ofFn (fun i : Fin (spanOf v u w) => raw v u w b (start v u w+↑i.val)))⟩

theorem limit (v u w : Word) :
    44713*records v u w≤margin v u w ∧ margin v u w≤44713*records v u w+1251964 := by
  unfold margin
  omega

theorem left (v u w : Word) (b : Bool) (i : Int) (l : i<start v u w) :
    raw v u w b i=plate (false,false,false) ((-i-2).toNat%1296677) := by
  have a := (limit v u w).1
  unfold records at a
  unfold start at l
  rw [raw,if_pos (by omega),west,triple,Word.outside _ _ (by omega),
    Word.outside _ _ (by omega),Word.outside _ _ (by omega)]

theorem same (v u w : Word) (b : Bool) :
    (seed v u w b).row westSide eastSide=raw v u w b := by
  funext p
  have s : (seed v u w b).start=start v u w := rfl
  have f : (seed v u w b).body.width=spanOf v u w := List.length_ofFn
  rw [Seed.row,s]
  split
  next l =>
    rw [westSide,atRing,left v u w b p l]
    congr 1
    unfold start margin at *
    omega
  simp only [f]
  split
  next l =>
    have h : start v u w+↑(p-start v u w).toNat=p := by omega
    simp only [seed,Word.bit,Word.lookup,List.getElem?_ofFn,dif_pos l,Option.getD_some,h]
  rw [rightBit,exactRow,Triple.east _ _ p (by unfold spanOf start at *;omega),
    Wall.eastern,LampStop.Carrier29.east,LampStop.Carrier29.east]
  congr 1
  unfold spanOf start at *
  omega

end Rule30.Succinct.Charge.Trio
