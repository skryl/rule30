import Rule30.SuccinctBalanceStream

/-! Literal installation of both compact NOR tables between common
exteriors. The left margin rounds the number of records up to a
multiple of 29. The first record on the right starts at site -1. -/
namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
set_option Elab.async false
set_option maxHeartbeats 3200000

def margin (v u : Word) := 850628*((max v.width u.width+28)/29)
def start (v u : Word) : Int := -1-↑(margin v u)
def spanOf (v u w : Word) := margin v u+size (twice w)+20
def westSide := ring 850628 (plate (false,false)) (by decide)
def seed (v u w : Word) (b : Bool) : Seed :=
  ⟨start v u,.lit (List.ofFn (fun i : Fin (spanOf v u w) => raw v u w b (start v u+↑i.val)))⟩

theorem limit (v u : Word) :
    29332*max v.width u.width≤margin v u ∧ margin v u≤29332*max v.width u.width+821296 := by
  unfold margin;omega

theorem spanSeed (v u w : Word) (b : Bool) :
    (seed v u w b).body.width=spanOf v u w := by
  simp only [seed,Word.width,List.length_ofFn]

theorem same (v u w : Word) (b : Bool) :
    (seed v u w b).row westSide eastSide=raw v u w b := by
  funext p
  have a := (limit v u).1
  have s : (seed v u w b).start=start v u := rfl
  rw [Seed.row,s]
  split
  · rw [westSide,atRing,(fixed v u w b).1 p (by unfold start at *;omega)]
    congr 1
    unfold start margin at *
    omega
  simp only [spanSeed]
  split
  next l =>
    have h : start v u+↑(p-start v u).toNat=p := by omega
    simp only [seed,Word.bit,Word.lookup,List.getElem?_ofFn,dif_pos l,Option.getD_some,h]
  rw [rightBit,(fixed v u w b).2 p (by unfold spanOf start at *;omega),Wall.eastern,
    LampStop.Carrier29.east,LampStop.Carrier29.east]
  congr 1
  unfold spanOf size start at *
  omega

end Rule30.Succinct.Charge.Double
