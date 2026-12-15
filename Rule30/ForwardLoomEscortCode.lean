import Rule30.ForwardLoomEscortCompare

/-! Finite patch from an arbitrary supplied gate on a right-blank reference.
For the generated family the reference and the strobe depend on length only. -/
namespace Rule30.ForwardLoom.Escort.Gate
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (g : Gate)

def left := edge g.program g.limit g.ticks
def shift := offset g.program g.ticks g.ref (g.address+1)
def width (r : Int) := (r-g.shift-g.left).toNat

theorem plate (e : Nat) : Base (g.row e) g.left 47 := wall _ _ _ _

theorem upper (e : Nat) (i : Int) (l : g.pin-↑g.ticks≤i) :
    g.row e i=g.ref.row e (i+g.shift) := by
  have b := initial g.program g.limit g.ticks (Focus.age g.ref e) (g.address+1) i l
  rw [offset,Focus.location] at b
  exact b

theorem blank (e : Nat) (r : Int) (h : Focus.origin g.ref r) (i : Int)
    (l : g.left+↑(g.width r)≤i) : g.row e i=false := by
  have a : g.ref.tap (g.address+1)≤g.ref.d := by unfold Fast.Clock.tap;omega
  have z := h.1
  unfold width shift offset origin at l
  rw [g.upper e i (by unfold pin;omega)]
  exact Focus.blank _ r h _ _ (by unfold shift offset origin;omega)

def code (f : Word → Gate) (r : Word → Int) : Encoding where
  left := ⟨List.ofFn (fun i : Fin 143 => bit (46-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := Watched.code.right
  start a := (f a).left
  data a := List.ofFn fun i : Fin ((f a).width (r a)) =>
    (f a).row (launch 0 a) ((f a).left+↑i.val)

theorem encoded (f : Word → Gate) (r : Word → Int) (w : Word)
    (a : Focus.origin (f w).ref (r w)) :
    (code f r).row w=(f w).row (launch 0 w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [plate _ _ _ h]
    simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (f w).left+↑(i-(f w).left).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ a _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.ForwardLoom.Escort.Gate

namespace Rule30.SparseTag.Tuned.Escort
open ForwardLoom.Escort (Gate)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (raw)

def table (N : Nat) (u v : Bits) : Gate where
  work := ForwardLoom.Scale.compare u v
  limit := v.length
  ref := basis N
  address := Duel.address N
  age := age N

def code (u v : Bits) := Gate.code (fun w => table w.length u v)
  (fun _ => ↑(raw program).length+2)

private theorem room (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock) (r : Int)
    (h : Focus.origin q r) (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

theorem encoded (m : Nat) (u v : Bits) (b : Bool) :
    (code u v).row (Duel.raw m m b)=install m u v b := by
  have z : Focus.origin (basis (Duel.size m m)) (↑(raw program).length+2) :=
    room _ _ (Focus.room (raw program)) (shift (Duel.size m m))
  rw [code,Gate.encoded]
  · rw [Duel.length]
    rfl
  rw [Duel.length]
  exact z

end Rule30.SparseTag.Tuned.Escort
