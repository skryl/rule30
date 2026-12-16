import Rule30.TagRelayApexSelvedgeWide

/-! Explicit encodings remain possible even if each input requires
a different additional multiple of 101 spins in the final reader. -/
namespace Rule30.TagRelay.Apex.Selvedge.Wide
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass (bit stock)
open ForwardLoom.Selvedge (background)
set_option Elab.async false

variable (r : List Bool → Nat) (program : List Bool → List Command)
  (label : List Bool → Nibble) (w : List Bool)

private def layout (m : List Bool → Nat) : Encoding where
  left := Selvedge.left
  right := ⟨[false],by decide⟩
  start := fun w => -↑(m w)
  data := fun w => List.ofFn (fun j : Fin (m w+38) =>
    board (r w) (program w) (label w) (-↑(m w)+j.val))

def encode := layout r program label (fun v => margin (r v) (program v))

theorem width : ((encode r program label).data w).length=margin (r w) (program w)+38 := by
  rw [encode,layout,List.length_ofFn]

theorem bound : ((encode r program label).data w).length≤
    25*Sequence.size (program w)+636554+217150*r w := by
  have := (budget (r w) (program w)).2
  rw [width]
  omega

private theorem laid (m : List Bool → Nat) (h : m w=margin (r w) (program w)) :
    (layout r program label m).row w=board (r w) (program w) (label w) := by
  funext j
  rw [Encoding.row]
  simp only [layout,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i l
    have a := (aligned (r w) (program w)).2.2.2
    rw [(initial _ _ _).west _ (by omega)]
    simp only [Selvedge.left,Period.read,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn,background,stock]
    exact bit.same (by omega)
  split
  · rw [show -↑(m w)+↑(j- -↑(m w)).toNat=j by omega]
  rw [east _ _ _ _ (by omega)]
  simp [Period.read]

theorem physical : (encode r program label).row w=board (r w) (program w) (label w) :=
  laid r program label w (fun v => margin (r v) (program v)) rfl

theorem encoded :
    Installed ((encode r program label).row w) (r w) (program w) (label w) := by
  rw [physical]
  exact initial _ _ _

end Rule30.TagRelay.Apex.Selvedge.Wide
