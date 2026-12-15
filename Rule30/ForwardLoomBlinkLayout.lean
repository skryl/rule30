import Rule30.ForwardLoomBlinkLight

/-! A fixed interval of data for each receiver and raw header.
Only the initial Queue launch depends on the physical input. -/
namespace Rule30.ForwardLoom.Blink
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Balance (Station)
open Scale (flips stop)
open Weave (trials)
open Lens (factor)

theorem layout (t : Nat) :
    site t=75362+49464*↑t ∧ clocked t=247002+164530*t := by
  have g (w : Weave.Script) (k : Nat) : flips (Escort.guard k w)=flips w := by
    induction k with
    | zero => rfl
    | succ k h => exact h
  have h : trials (stage t).tape=2*(t+1)+1 := by
    rw [tape,(Escort.balance _ true _).2]
    rfl
  have d : flips (stage t).tape=0 := by rw [tape,g];rfl
  have a := Scale.layout (stage t).tape (stage t).threshold
  have e : (stage t).threshold=t+1 := Nat.zero_add _
  rw [h,d,e] at a
  unfold site Station.point clocked finish
  rw [e];omega

namespace Mount
variable (q : Mount) (e : Nat) (r : Int)

def width := (r-q.shift-(stage q.t).edge).toNat

theorem blank (h : Focus.origin q.ref r) (i : Int)
    (l : (stage q.t).edge+↑(q.width r)≤i) : q.physical e i=false := by
  have a : q.ref.tap (q.address+1)≤q.ref.d := by
    unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap;omega
  have z := h.1
  unfold width shift at l
  rw [q.initial e i (by omega)]
  exact Focus.blank _ r h _ _ (by unfold shift;omega)

variable (layout : Nat → Mount) (m : Nat → Nat) (w : Word)

def encode (layout : Nat → Mount) (m : Nat → Nat) (r : Int) : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start v := (stage (layout v.length).t).edge
  data v :=
    let q := layout v.length
    List.ofFn fun i : Fin (q.width r) =>
      q.physical (factor (m v.length)*launch 0 v) ((stage q.t).edge+↑i.val)

theorem encoded (a : Focus.origin (layout w.length).ref r) :
    (encode layout m r).row w=
      (layout w.length).physical (factor (m w.length)*launch 0 w) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  split
  · rename_i h
    have b : Base ((layout w.length).physical (factor (m w.length)*launch 0 w)) (stage (layout w.length).t).edge 47 :=
      (stage (layout w.length).t).wall (preset _ ((layout w.length).source (factor (m w.length)*launch 0 w)))
    rw [b _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (stage (layout w.length).t).edge+
      ↑(i-(stage (layout w.length).t).edge).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ a _ (by omega)]
  simp [Watched.code,Period.read]

end Mount
end Rule30.ForwardLoom.Blink
