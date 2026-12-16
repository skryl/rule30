import Rule30.DoubleRelayBobbinTrackLocatorGeometry

/-! Any two different records disagree in finite time. The necessary recording horizon is uniform over all shorter competing extents. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

variable {x : Row} {a b s t B : Nat}

theorem overlap (r : Clock.Root x) (e : Paired (log x a s) (log x b t) B)
    (l : extent a s≤B) (h : extent b t≤B) :
    extent a s=extent b t := by
  rw [←width r l,←width r h]
  exact Origin.finite e

/-- At the true elapsed time s, agreeing with an alternative having a
smaller advance b forces the corresponding left-edge clock to fit
strictly outside the recovered region. -/
theorem exclusion (r : Clock.Root x) (e : Paired (log x a s) (log x b t) B)
    (y : extent a s=extent b t) (h : b<a) {j : Nat}
    (l : extent a s+2*j≤B) :
    extent a s+j<Clock.bound (a-b) := by
  have u := range r e y l
  apply Classical.byContradiction
  intro m
  apply r.no_return (show 0<a-b by omega) (a+s+j)
  unfold Clock.Returns
  rw [show a+s+j+(a-b)=b+t+j by unfold extent at y;omega]
  exact fun i hi => (u i (by omega)).symm

def budget (y : Nat) := y+2*(2^y-y)

theorem enough (y : Nat) : y≤budget y := Nat.le_add_right ..

private theorem lower (r : Clock.Root x) (e : Paired (log x a s) (log x b t) B)
    (y : extent a s=extent b t) (l : budget (extent a s)≤B) : a≤b := by
  apply Nat.le_of_not_gt
  intro h
  have u := exclusion r e y h l
  have g : Clock.bound (a-b)≤2^extent a s :=
    Nat.pow_le_pow_right (by decide) (show 2*(a-b)≤extent a s by unfold extent;omega)
  omega

theorem distinct (r : Clock.Root x) (e : Paired (log x a s) (log x b t) B)
    (l : budget (extent a s)≤B) (h : extent b t≤B) :
    a=b ∧ s=t := by
  have y := overlap r e (Nat.le_trans (enough _) l) h
  have v := lower r e y l
  have u := lower r (fun i j => (e i j).symm) y.symm (by rwa [←y])
  unfold extent at y
  omega

theorem permanent (r : Clock.Root x) (e : log x a s=log x b t) :
    a=b ∧ s=t :=
  distinct r (B:=budget (extent a s)+extent b t) (fun _ _ => by rw [e])
    (by omega) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Locator
