import Rule30.ForwardLoomSparkLight

/-! A fixed interval of data for each receiver and raw header.
Only the initial Queue launch depends on the physical input. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Lens (factor)

namespace Mount
variable (q : Mount) (e : Nat) (r : Int)

def width := (r-q.shift-(site 0)).toNat

theorem blank (h : Focus.origin q.ref r) (i : Int)
    (l : (site 0)+↑(q.width r)≤i) : q.physical e i=false := by
  have a : q.ref.tap (rank q.command)≤q.ref.d := by
    unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap;omega
  have z := h.1
  unfold width shift at l
  rw [q.initial e i (by omega)]
  exact Focus.blank _ r h _ _ (by unfold shift;omega)

variable (layout : Nat → Mount) (m : Nat → Nat) (w : Word)

def encode (layout : Nat → Mount) (m : Nat → Nat) (r : Int) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data v :=
    let q := layout v.length
    List.ofFn fun i : Fin (q.width r) =>
      q.physical (factor (m v.length)*launch 0 v) ((site 0)+↑i.val)

theorem encoded (a : Focus.origin (layout w.length).ref r) :
    (encode layout m r).row w=
      (layout w.length).physical (factor (m w.length)*launch 0 w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · rename_i h
    have b : Base ((layout w.length).physical (factor (m w.length)*launch 0 w)) (site 0) 47 :=
      ((layout w.length).awake _).1
    rw [b _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (site 0)+
      ↑(i-(site 0)).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ a _ (by omega)]
  simp [Watched.code,Period.read]

end Mount
end Rule30.ForwardLoom.Spark
