import Rule30.DoubleRelayBobbinTrackPostFoldbackSingle

/-! Uniform outputs. Constant zero has two eventual constant
preimages. Constant one permits a spatial period of three. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

variable {x : Row} {a p : Nat} {b : Bool}

private theorem zeroState (w : Pair) :
    prev false (prev false (prev false w))=prev false (prev false w) := by
  obtain ⟨c,d⟩ := w
  cases c <;> cases d <;> rfl

private theorem oneState (w : Pair) :
    prev true (prev true (prev true (prev true w)))=prev true w := by
  obtain ⟨c,d⟩ := w
  cases c <;> cases d <;> rfl

theorem blank (h : Flat (Rule30.step x) a false) : Exterior x (a+2) 1 := by
  apply back
  intro i l
  change x (i-1)=x i
  have z := zeroState (cell x (i+2))
  rw [←h (i+2) (by omega),←earlier,show i+2-1=i+1 by omega,h _ (by omega)] at z
  have e : cell x i=prev false (cell x (i+1)) := by
    rw [←h (i+1) (by omega),←earlier,show i+1-1=i by omega]
  rw [←e,←h i (by omega),←earlier] at z
  exact congrArg Prod.fst z

theorem filled (h : Flat (Rule30.step x) a true) : Exterior x (a+1) 3 := by
  apply back
  intro i l
  have z := oneState (cell x (i+1))
  have equ (j : Int) (r : j< -↑a) : prev true (cell x j)=cell x (j-1) := by
    rw [←h _ r,←earlier]
  rw [equ _ (by omega),show i+1-1=i by omega,equ _ (by omega),equ _ (by omega),
    equ _ (by omega),show i-1-1-1=i-3 by omega] at z
  exact congrArg Prod.fst z

theorem plain (h : Flat (Rule30.step x) a b) (m : 3∣p) : Exterior x (a+2) p := by
  cases b
  · simpa using scale (blank h) p
  obtain ⟨p,rfl⟩ := m
  exact enlarge (scale (filled h) p) (by omega)

theorem once (h : Exterior (Rule30.step x) a p) (l : 0<p) (m : 3∣p) :
    Exterior x (a+3*p+2) (2*p) := by
  rcases splitLive h l with e|⟨b,e⟩
  · exact single h l e
  rw [Nat.mul_comm 2 p]
  exact enlarge (scale (plain e m) 2) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
