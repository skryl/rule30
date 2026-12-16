import Rule30.PentaVeilWalk
import Rule30.CompassQueueEncoding

/-! One finite patch on fixed blank tails. Its endpoints depend on
the chosen fixed panel header and the input length. -/
namespace Rule30.Penta.Veil.Boot
open Rotor.Front.Pair.Compass
set_option Elab.async false

def west (d : List Bool) (m : Nat) : Int :=
  -2*↑((Chime.device d).P*(3*R m)+1)

def east (d : List Bool) : Int := d.length+1

def patch (d w : List Bool) :=
  List.ofFn fun i : Fin (east d+1-west d w.length).toNat =>
    board (Chime.device d) w (west d w.length+↑i.val)

def code (d : List Bool) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start := fun w => west d w.length
  data := patch d

theorem finite (d w : List Bool) (i : Int) (l : i<west d w.length ∨ east d<i) :
    board (Chime.device d) w i=false := by
  let q := Chime.device d
  change board q w i=false
  rw [board,q.fromSeed]
  rcases l with a|a
  · have b := Nat.mul_le_mul_left q.P (bounded q w)
    rw [Ruler.frame]
    apply (q.e.start.after _).2
    change _<(0:Int)-_
    unfold west at a
    change i< -2*↑(q.P*(3*R w.length)+1) at a
    omega
  have h : ∀ j>east d,q.e.seed j=false := HeadSplit.above _ _
  exact (Pulse.dark h _).2 _ a

theorem raw (d w : List Bool) : (code d).row w=board (Chime.device d) w := by
  funext i
  rw [Encoding.row]
  change (if i<west d w.length then Watched.code.right.read (west d w.length-i-1).toNat else
    let k := (i-west d w.length).toNat
    if h : k<(patch d w).length then (patch d w).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch d w).length))=_
  split
  · rename_i h
    rw [finite _ _ _ (.inl h)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show west d w.length+↑(i-west d w.length).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [finite _ _ _ (.inr (by omega))]
  simp [Watched.code,Period.read]

theorem blank (d w : List Bool) :
    (code d).left.bits=[false] ∧ (code d).right.bits=[false] ∧
    (code d).start w=west d w.length ∧
    ((code d).data w).length=(east d+1-west d w.length).toNat :=
  ⟨rfl,rfl,rfl,List.length_ofFn⟩

theorem header (d w : List Bool) :
    Tally.stored d.length 1 ((code d).row w)=d := by
  rw [raw,board,Queue.retained]

end Rule30.Penta.Veil.Boot
