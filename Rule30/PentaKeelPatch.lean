import Rule30.PentaKeelSlot

/-! A finite, computable installation for the same fixed source.
No input word, length, address table or initial date is provided
to the observer after installation. -/
namespace Rule30.Penta.Keel
open Rotor.Front.Pair.Compass
open Sail (panel)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def west (m : Nat) : Int := -2*↑(32*2^(rank m+1)+1 : Nat)
def patch (w : Word) :=
  List.ofFn fun i : Fin (3-west w.length).toNat =>
    board w (west w.length+↑i.val)

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := fun w => west w.length
  data := patch

theorem finite (w : Word) (i : Int) (l : i<west w.length ∨ 2<i) :
    board w i=false := by
  rw [board,panel.fromSeed]
  rcases l with a|a
  · have b : seed w<2^(rank w.length+1) := (calibration w _).1
    rw [Ruler.frame]
    apply (panel.e.start.after _).2
    change _<(0:Int)-_
    unfold west at a
    rw [show panel.P=32 from rfl]
    omega
  have h : ∀ j>(2:Int),panel.e.seed j=false := HeadSplit.above _ _
  exact (Pulse.dark h _).2 _ a

theorem raw (w : Word) : code.row w=board w := by
  funext i
  rw [Encoding.row]
  change (if i<west w.length then Watched.code.right.read (west w.length-i-1).toNat else
    let k := (i-west w.length).toNat
    if h : k<(patch w).length then (patch w).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch w).length))=_
  split
  · rename_i h
    rw [finite _ _ (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show west w.length+↑(i-west w.length).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [finite _ _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem blank (w : Word) :
    code.left.bits=[false] ∧ code.right.bits=[false] ∧ code.start w=west w.length ∧
      (code.data w).length=(3-west w.length).toNat :=
  ⟨rfl,rfl,rfl,List.length_ofFn⟩

theorem fixed (a : Two.CM.Table) (c : Two.CM.State) :
    detects Fixed.source (code.row (CM.input a c)) ↔ Two.CM.Terminates a c := by
  rw [raw,source]
  exact CM.terminates a c

end Rule30.Penta.Keel
