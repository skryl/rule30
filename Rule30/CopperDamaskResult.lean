import Rule30.CopperDamaskCounter

/-! Every split and feed pair from the two-counter construction. The single register edit leaves the entire digit array unchanged, changes the comparison array and reverses the detector. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
open DoubleRelay.Bobbin
set_option Elab.async false

open Weave
open Weave.Counter (Cell Program pack order chosen address pending digit compared controller symbols)
variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) (k d : Nat)

theorem counter (h : d<k+1) :
    let c := controller p
    let a := symbols n
    let t := kit a c
    let w := old p s k d
    let l := w.length
    let r := run (row t w)
    let g := bitValue p s k d
    r (tick (lead l)) (place (width t l) (lead l)+4)=g ∧
    extract a c l r false=middle p s k d ∧
    extract a c l r true=fresh p s k d ∧ informs t l r g := by
  have a := ordinary (symbols n) _ (firstMode p s k d) (nextMode p s k d h)
  have b := loaded (symbols n) _ (firstMode p s k d)
  have z : Track.step (controller p) (old p s k d)=middle p s k d :=
    (Counter.partition _ _ _ _ h).step
  have y : Track.step (controller p) (middle p s k d)=fresh p s k d :=
    (Counter.distribute _ _ _ _).step
  dsimp only at a b
  rw [z,y] at a
  rw [z,chosenBit p s k d h] at b
  exact ⟨b.1,a.1,a.2,b.2⟩

theorem intervention (h : d<k+1) :
    let c := controller p
    let a := symbols n
    let t := kit a c
    let w := old p s k d
    let l := w.length
    let r := Skein.altered (row t w) (tick (lead l)) (place (width t l) (lead l)+4)
    extract a c l r false=middle p s k d ∧
    extract a c l r true≠fresh p s k d ∧ informs t l r (!bitValue p s k d) := by
  have a := editedPair (symbols n) _ (firstMode p s k d) (nextMode p s k d h)
  have z : Track.step (controller p) (old p s k d)=middle p s k d :=
    (Counter.partition _ _ _ _ h).step
  dsimp only at a
  rw [z,chosenBit p s k d h,changedWord] at a
  exact ⟨a.1,fun e => different p s k d h (a.2.1.symm.trans e),a.2.2⟩

end Rule30.Copper.Damask
