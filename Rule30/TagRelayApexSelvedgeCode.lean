import Rule30.TagRelayApexSelvedgeStock

/-!
A single encoding with fixed outward periods. The margin has the
same residue for every finite program, so the same literal list of
101 digits realizes the desired absolute phase at every length.
-/
namespace Rule30.TagRelay.Apex.Selvedge
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass (bit stock)
open ForwardLoom.Selvedge (background)
set_option Elab.async false

def left : Period :=
  ⟨List.ofFn (fun r : Fin 101 => bit (64-r.val)),by rw [List.length_ofFn];decide⟩

private def layout (program : List Bool → List Command) (label : List Bool → Nibble)
    (m : List Bool → Nat) : Encoding where
  left := left
  right := ⟨[false],by decide⟩
  start := fun w => -↑(m w)
  data := fun w => List.ofFn (fun j : Fin (m w+38) =>
    board (program w) (label w) (-↑(m w)+j.val))

def encode (program : List Bool → List Command) (label : List Bool → Nibble) :=
  layout program label (fun w => margin (program w))

theorem literal (cs : List Command) (j : Int) (h : j< -↑(margin cs)) :
    left.read (-↑(margin cs)-j-1).toNat=background j := by
  have a := (aligned cs).2.2.2
  simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    background,stock]
  exact bit.same (by omega)

variable (program : List Bool → List Command) (label : List Bool → Nibble) (w : List Bool)

theorem width : ((encode program label).data w).length=margin (program w)+38 := by
  rw [encode,layout,List.length_ofFn]

theorem bound :
    ((encode program label).data w).length≤25*Sequence.size (program w)+636554 := by
  have := (budget (program w)).2
  rw [width]
  omega

private theorem realize (e : Encoding) (x : Row) (w : List Bool) (a : Int) (d : Nat)
    (s : e.start w=a)
    (h : e.data w=List.ofFn (fun j : Fin d => x (a+j.val)))
    (l : ∀j : Int,j<a → e.left.read (a-j-1).toNat=x j)
    (r : ∀j : Int,a+↑d≤j → e.right.read ((j-a).toNat-d)=x j) : e.row w=x := by
  funext j
  rw [Encoding.row]
  simp only [s,h,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact l j ‹_›
  split
  · rw [show a+↑(j-a).toNat=j by omega]
  exact r j (by omega)

private theorem laid (m : List Bool → Nat) (h : m w=margin (program w)) :
    (layout program label m).row w=board (program w) (label w) := by
  refine realize (layout program label m) (board (program w) (label w)) w
    (-↑(m w)) (m w+38) rfl rfl ?_ ?_
  · intro j l
    rw [h] at l ⊢
    exact (literal _ _ l).trans ((initial _ _).west _ l).symm
  · intro j l
    rw [east _ _ _ (by omega)]
    simp [layout,Period.read]

theorem physical : (encode program label).row w=board (program w) (label w) :=
  laid program label w (fun v => margin (program v)) rfl

theorem encoded : Installed ((encode program label).row w) (program w) (label w) := by
  rw [physical]
  exact initial _ _

end Rule30.TagRelay.Apex.Selvedge
