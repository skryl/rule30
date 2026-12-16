import Rule30.PentaKeelMate

/-! Crop the entire installation to the observed suffix, on two blank
tails. Complementary input words now differ at exactly one site. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word line)
open Sail (panel)
set_option Elab.async false

def cells (w : Word) :=
  List.ofFn fun i : Fin (3-edge w.length).toNat =>
    board w (edge w.length+↑i.val)

def strip : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := fun w => edge w.length
  data := cells

theorem installed (w : Word) : Has (strip.row w) w := by
  intro i v
  rw [Encoding.row]
  change (if i<edge w.length then Watched.code.right.read (edge w.length-i-1).toNat else
    let k := (i-edge w.length).toNat
    if h : k<(cells w).length then (cells w).get ⟨k,h⟩
    else Watched.code.right.read (k-(cells w).length))=_
  rw [if_neg (by omega)]
  dsimp only
  split
  · simp only [cells,List.get_eq_getElem,List.getElem_ofFn]
    rw [show edge w.length+↑(i-edge w.length).toNat=i by omega]
  rename_i h
  simp only [cells,List.length_ofFn] at h
  rw [finite _ _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem below (w : Word) (i : Int) (l : i<edge w.length) : strip.row w i=false := by
  rw [Encoding.row,if_pos (show i<strip.start w from l)]
  simp [strip,Watched.code,Period.read]

theorem sizeStrip (w : Word) :
    strip.left.bits=[false] ∧ strip.right.bits=[false] ∧
    strip.start w=edge w.length ∧ (strip.data w).length=station w.length+5 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change (cells w).length=_
  rw [cells,List.length_ofFn,edge,←where_at,Sail.ray,station];omega

def change (x : Row) (a : Int) : Row := fun i => if i=a then !x i else x i

theorem pairStrip {w : Word} (l : w≠[]) :
    strip.row (invert w)=change (strip.row w) (edge w.length) := by
  funext i
  rw [change]
  by_cases e : i<edge w.length
  · rw [if_neg (by omega),below w i e,below _ _ (by rw [invertLength];exact e)]
  rw [installed w i (by omega),installed _ _ (by rw [invertLength];omega)]
  split
  · rename_i h
    subst i
    exact Bool.eq_not_of_ne (opposite l).1
  · exact commonEast l _ (by omega)

theorem stripSource (p : CTS.Program) (w : Word) :
    detects p (strip.row w) ↔ ∃k,line p w k=[] := interchangeable p (installed w)

theorem stripFixed (a : Two.CM.Table) (c : Two.CM.State) :
    detects Fixed.source (strip.row (CM.input a c)) ↔ Two.CM.Terminates a c :=
  (stripSource _ _).trans (CM.terminates _ _)

end Rule30.Penta.Keel
