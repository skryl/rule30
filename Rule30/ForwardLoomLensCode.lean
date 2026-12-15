import Rule30.ForwardLoomLensMount

/-! Finite encodings with length-selected speed and receiver.
The sole input-dependent argument is the initial Queue launch. -/
namespace Rule30.ForwardLoom.Lens
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Balance (Station)

variable (layout : Nat → Station) (m : Nat → Nat) (r : Int) (w : Word)

def encode : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start v := (layout v.length).edge
  data v :=
    let s := layout v.length
    let e := factor (m v.length)*launch 0 v
    List.ofFn fun i : Fin (s.width r) => s.start e (s.edge+↑i.val)

theorem encoded (a : Focus.origin (layout w.length).ref r) :
    (encode layout m r).row w=
      (layout w.length).start (factor (m w.length)*launch 0 w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · rename_i h
    have b : Base ((layout w.length).start _) (layout w.length).edge 47 :=
      (layout w.length).wall ((layout w.length).source (factor (m w.length)*launch 0 w))
    rw [b _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (layout w.length).edge+↑(i-(layout w.length).edge).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [Station.blank _ _ _ a _ (by omega)]
  simp [Watched.code,Period.read]

theorem origin (p : CTS.Program) (f : Glass.Rule) (n : Nat) :
    Focus.origin (Glass.ref p f n) (Glass.right p) := by
  have g : Glass.Covers (Glass.ref p f n) (Glass.root p).c (Glass.root p).c.d :=
    (Glass.root p).header f (n+1)
  have b : Focus.origin (Glass.root p).c (Glass.right p) := Focus.room _
  refine ⟨by rw [g.d];exact b.1,?_⟩
  intro i h
  exact (g.x i (Int.le_trans b.1 h)).trans (b.2 _ h)

end Rule30.ForwardLoom.Lens
