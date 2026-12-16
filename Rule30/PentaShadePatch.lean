import Rule30.PentaShadeBoot

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

open Rotor.Front.Pair.Compass
open Veil.Boot (west east)

def patch (d z w : List Bool) :=
  List.ofFn fun i : Fin (east d+1-west d (w++z).length).toNat =>
    row (Chime.device d) w z (west d (w++z).length+↑i.val)

def code (d z : List Bool) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := fun w => west d (w++z).length
  data := patch d z

theorem finite (d z w : List Bool) (i : Int) (l : i<west d (w++z).length ∨ east d<i) :
    row (Chime.device d) w z i=false := by
  let q := Chime.device d
  change row q w z i=false
  rw [row,q.fromSeed]
  rcases l with a|a
  · have b := Nat.mul_le_mul_left q.P (limit q w z)
    rw [Ruler.frame]
    apply (q.e.start.after _).2
    change _<(0:Int)-_
    unfold Veil.Boot.west at a
    change i< -2*↑(q.P*(3*R (w++z).length)+1) at a
    omega
  have h : ∀ j>east d,q.e.seed j=false := HeadSplit.above _ _
  exact (Pulse.dark h _).2 _ a

theorem compile (d z w : List Bool) : (code d z).row w=row (Chime.device d) w z := by
  funext i
  rw [Encoding.row]
  change (if i<west d (w++z).length then Watched.code.right.read (west d (w++z).length-i-1).toNat else
    let k := (i-west d (w++z).length).toNat
    if h : k<(patch d z w).length then (patch d z w).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch d z w).length))=_
  split
  · rename_i h
    rw [finite _ _ _ _ (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show west d (w++z).length+↑(i-west d (w++z).length).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [finite _ _ _ _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem blank (d z w : List Bool) :
    (code d z).left.bits=[false] ∧ (code d z).right.bits=[false] ∧
    (code d z).start w=west d (w++z).length ∧
    ((code d z).data w).length=(east d+1-west d (w++z).length).toNat :=
  ⟨rfl,rfl,rfl,List.length_ofFn⟩

end Rule30.Penta.Shade
