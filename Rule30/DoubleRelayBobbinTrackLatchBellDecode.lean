import Rule30.DoubleRelayBobbinTrackLatchBellGap

/-! Five consecutive high pulses suffice to authenticate a three-high
witness. The two middle residues locate the pair of ten-command gaps.
We use a finite check of the eight possible phases and nine widths. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Edges (p d r : Nat) :=
  (tone p d=4 → r≠1 ∧ p≠5 ∧ ((r=2 ∨ p=4) → d=10)) ∧
  (tone p d=3 → (p≠1 → 2≤r ∧ r≤5) ∧ (r=4 → p=2 ∧ d=10) ∧
    (2≤p → p≤5 → r≠5 → p=4 ∨ r=4))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
private theorem edges : ∀p : Fin 8,∀n : Fin 9,let d := n.val+6
    valid p.val d → Edges p.val d ((p.val+d)%8) := by
  simp only [valid,Edges]
  decide +kernel

theorem refine_edge {i j : Nat} (g : valid (i%8) (j-i)) :
    Edges (i%8) (j-i) (j%8) := by
  have l := g.1
  have e := g.2.1
  have h := edges ⟨i%8,by omega⟩ ⟨j-i-6,by omega⟩
  dsimp only at h
  rw [show j-i-6+6=j-i by omega,show (i%8+(j-i))%8=j%8 by omega] at h
  exact h g

theorem decode {i j k l r : Nat}
    (a : valid (i%8) (j-i)) (b : valid (j%8) (k-j))
    (c : valid (k%8) (l-k)) (d : valid (l%8) (r-l))
    (a' : tone (i%8) (j-i)=4) (b' : tone (j%8) (k-j)=3)
    (c' : tone (k%8) (l-k)=3) (d' : tone (l%8) (r-l)=4) :
    (j=i+10 ∧ k=i+20) ∨ (l=k+10 ∧ r=k+20) := by
  obtain ⟨q,_,first⟩ := (refine_edge a).1 a'
  obtain ⟨_,w,last⟩ := (refine_edge d).1 d'
  obtain ⟨lower,upper⟩ := ((refine_edge b).2 b').1 q
  rcases ((refine_edge c).2 c').2.2 lower upper w with h|h
  · obtain ⟨p,t⟩ := ((refine_edge b).2 b').2.1 h
    have u := first (.inl p)
    omega
  · have u := ((refine_edge c).2 c').2.1 h
    have t := last (.inr h)
    omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
