import Rule30.DoubleRelayBobbinTrackPostFoldbackThirdLabel

/-! A valid traversal by a multiple of eight steps cannot exchange the
two ordered candidates while carrying both lower comparisons along. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

def Segment (s t : Group) (n : Nat) :=
  height t<height s ∨
  (height t=height s ∧ face t=(face s+n*(height s%2))%8)

theorem path (g : Int → Group) (j : Int) (n : Nat)
    (s : ∀i≤j,lower (g i) (g (i-1))) :
    Segment (g j) (g (j-↑n)) n := by
  induction n with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero]
    right
    simp [face]
  | succ n ih =>
    have e := s (j-↑n) (by omega)
    rw [show j-↑(n+1:Nat)=j-↑n-1 by omega]
    unfold Segment at *
    unfold lower at e
    rcases ih with h|⟨h,f⟩ <;> rcases e with q|⟨q,u⟩
    · exact Or.inl (Nat.lt_trans q h)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    refine Or.inr ⟨q.trans h,?_⟩
    rw [u,f,h,Nat.succ_mul]
    omega

theorem separated {p : Nat} (d : 8∣p) (g : Int → Group) (j : Int)
    (e : valid (g j)) (s : ∀i≤j,lower (g i) (g (i-1))) :
    g (j-↑p)≠swap (g j) := by
  intro w
  have z := path g j p s
  obtain ⟨h,r⟩ := orient e
  rw [w,Segment,h] at z
  have l : 8∣p*(height (g j)%2) := Nat.dvd_mul_right_of_dvd d _
  have k : face (g j)<8 := Nat.mod_lt _ (by decide)
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
