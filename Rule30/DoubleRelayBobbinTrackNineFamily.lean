import Rule30.DoubleRelayBobbinTrackNineLink

/-! One shared width accepts arbitrarily many different first alarm times. Each physical switch reads a single input bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Nine (row starts aPin bPin cPin trigger pins intact detects)

def unary (j k : Nat) := List.replicate k true ++ List.replicate (j-k) false

theorem weight (j k : Nat) : ones (unary j k)=k := by
  simp [ones,unary,List.filter_replicate]

theorem span (g : k≤j) : (unary j k).length=j := by
  simp [unary];omega

theorem unaryStarts (g : k≤j) : starts (unary j k) (ones (unary j k)) := by
  rw [weight]
  refine ⟨by rw [span g];exact g,?_,?_⟩
  · intro i z
    rw [unary,List.getElem?_append_left (by simp;omega),List.getElem?_replicate,if_pos z]
  rw [unary,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self,
    List.getElem?_replicate]
  split <;> rfl

theorem switches (h : Layout w b e m) :
    w[2]?=some (image b e m e 271) ∧
    (∀i<e.length, w[4+4*i]?=some (!image b e m e
      (Rotor.Front.Pair.Compass.Queue.Flare.Nine.lane (initialIndex e m+i)))) := by
  refine ⟨?_,?_⟩
  · rw [image,Rotor.Front.Pair.Compass.Queue.Flare.Nine.control,controlAt h]
  intro i z
  rw [image,Rotor.Front.Pair.Compass.Queue.Flare.Nine.letter _ _ _ (Nat.le_of_lt z),
    recordAt h z,List.getElem?_eq_getElem z]
  simp

def source (b : Bool) (j k m : Nat) := spread (program b (unary j k) m)
def board (b : Bool) (j k m : Nat) := image b (unary j k) m (unary j k)

theorem family (j : Nat) : ∃m,∀k≤j,
    (∀b, Layout (source b j k m) b (unary j k) m) ∧
    Column.initialPair (board false j k m) (302+286*(6*(j+m)+m+1+k)) ∧
    Column.Heartbeat.breaks (board false j k m) (303+286*(6*(j+m)+m+1+k)) ∧
    Column.Heartbeat.intact (board true j k m) := by
  obtain ⟨m,h⟩ := supply j
  refine ⟨m,fun k g => ?_⟩
  have l := h _ (span g)
  obtain ⟨_,a,t⟩ := firing (l false) (unaryStarts g)
  have r : index (unary j k) m=6*(j+m)+m+1+k := by
    rw [index,initialIndex,extent,span g,weight]
  rw [r] at a t
  exact ⟨l,a,t,(shielded (l true) _).2⟩

end Rule30.DoubleRelay.Bobbin.Track.Nine
