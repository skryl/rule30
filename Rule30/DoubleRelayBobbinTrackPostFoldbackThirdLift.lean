import Rule30.DoubleRelayBobbinTrackPostFoldbackThirdGroup

/-! A period aligned modulo eight cannot double twice in any
three consecutive inverse evaluations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

variable {x : Row} {a p : Nat}

theorem forced (h : Exterior (Rule30.step (Rule30.step (Rule30.step x))) a p)
    (z : Exterior (Rule30.step (Rule30.step x)) a (2*p))
    (w : Exterior (Rule30.step x) a (2*p)) (r : Exterior x a (2*(2*p)))
    (m : 8∣p) :
    Tail (Rule30.step (Rule30.step x)) p ∨ Tail x (2*p) := by
  by_cases d : Tail (Rule30.step (Rule30.step x)) p
  · exact Or.inl d
  right
  apply Classical.byContradiction
  intro e
  let j : Int := -↑a-3
  have v := sound h w d e (j:=j) (by unfold j;omega)
  apply separated m (group x p) j v _ (exchange z w r (by unfold j;omega))
  intro i l
  have f : i+1< -↑a := by unfold j at l;omega
  have q := sound h w d e (j:=i-1) (by omega)
  rw [progress h w f] at q ⊢
  exact table _ _ (sound h w d e f) q

theorem live (h : Exterior (Rule30.step (Rule30.step (Rule30.step x))) a p)
    (l : 0<p) (m : 8∣p) (v : Live (Rule30.step (Rule30.step (Rule30.step x)))) :
    Exterior x (a+15*p+6) (2*p) := by
  have z := single h l v
  have w := doubleLive h l v
  have r := single w (by omega) (previousLive (previousLive v))
  rw [show a+9*p+4+3*(2*p)+2=a+15*p+6 by omega] at r
  apply trim r (by omega)
  rcases forced (enlarge h (by omega)) (enlarge z (by omega)) (enlarge w (by omega)) r m with g|g
  · obtain ⟨a',q⟩ := g
    exact ⟨_,doubleLive q l (previousLive v)⟩
  exact g

theorem three (h : Exterior (Rule30.step (Rule30.step (Rule30.step x))) a p)
    (l : 0<p) (m : 8∣p) (v : Live (Rule30.step (Rule30.step (Rule30.step x))) ∨ 3∣p) :
    Exterior x (a+15*p+6) (2*p) := by
  rcases splitLive h l with g|⟨b,g⟩
  · exact live h l m g
  rcases v with f|d
  · exact live h l m f
  exact enlarge (twice (plain g d) l (Or.inr d)) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
