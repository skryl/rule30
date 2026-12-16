import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareTilt

/-! If all directional derivatives except possibly the first
are nearly constant, subtracting their dominant linear form
leaves a nearly constant coloring on the zero half-cube. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
set_option Elab.async false


def slope (f : Paint) (j : Nat) := cross (axis f (j+1) false) (axis f (j+1) true)
def tail (u : Nat → Bool) := fun i => u (i+1)
def linear (u : Nat → Bool) : Paint
  | [] => false
  | b::w => (b && u 0) ^^ linear (tail u) w
def residual (f : Paint) (u : Nat → Bool) : Paint := cross (side f false) (linear u)

theorem slopeSweep {f : Nat → Paint} (s : Sweep f) (j : Nat) :
    Sweep (fun i => slope (f i) j) := by
  intro i
  funext w
  have e (w : Word) : f i (true::w)=f (i+1) (false::w) := congrFun (s i) w
  simp [side,slope,cross,axis,put,e]

theorem coefficient (u : Nat → Bool) {j : Nat} {w : Word} (h : j≤w.length) :
    (linear u (put false j w) ^^ linear u (put true j w))=u j := by
  induction j generalizing w u with
  | zero =>
    rw [put,put,linear,linear]
    cases u 0 <;> cases linear (tail u) w <;> rfl
  | succ j ih =>
    cases w with
    | nil => contradiction
    | cons x w =>
      rw [List.length_cons] at h
      rw [put,put,linear,linear]
      have e : ∀x y z : Bool,((x ^^ y) ^^ (x ^^ z))=(y ^^ z) := by decide
      rw [e]
      exact ih _ (by omega)

theorem corrected (n : Nat) (f : Paint) (u : Nat → Bool) {j : Nat} (l : j<n+1)
    (t : tilt (n+1) (slope f j)=u j) :
    edges (n+1) (residual f u) j≤few (n+1) (slope f j) := by
  rw [←noisy,split,t]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  apply Nat.le_of_eq
  rw [edges, Nat.add_sub_cancel]
  apply equalMass
  intro w h
  change w.length=n at h
  have e : ∀x y a b : Bool,((x ^^ a) ^^ (y ^^ b))=((x ^^ y) ^^ (a ^^ b)) := by decide
  simp only [slope,residual,cross,side,axis,put]
  rw [e,coefficient u (show j≤w.length by omega)]

def Narrow (n : Nat) (f : Paint) :=
  ∀j<n+1,4*((n+1)*few (n+1) (slope f j))<2^(n+1)

theorem narrow {n : Nat} {f : Paint} (h : Narrow n f) {j : Nat} (l : j<n+1) :
    clearAt (n+1) (slope f j) := by
  have e := h j l
  rw [Nat.succ_mul n] at e
  unfold clearAt
  omega

theorem flat {n : Nat} {f : Paint} {u : Nat → Bool} (h : Narrow n f)
    (e : ∀j<n+1,tilt (n+1) (slope f j)=u j) :
    clearAt (n+1) (residual f u) := by
  obtain ⟨j,l,b⟩ := major n (edges (n+1) (residual f u))
  have c := Nat.le_trans (minority _ _) b
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.le_trans c (Nat.mul_le_mul_left _ (corrected n f u l (e j l)))))
    (h j l)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
