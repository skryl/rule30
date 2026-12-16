import Rule30.DoubleRelayBobbinTrackLatchSpaced

/-! The 27-command guarantee for Four.Hit is sharp. One periodic
mask at spacing 26 blocks every one of the four signatures. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Four
set_option Elab.async false

def mask (i : Nat) := decide (i%120≠0 ∧ i%120≠34 ∧ i%120≠60 ∧ i%120≠90)

theorem distance (i j : Nat) (h : i<j) (l : j<i+26) :
    mask i=true ∨ mask j=true := by
  rw [mask,mask,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem blocked {r : Nat → Prop} (u : Tuned r 0) (j : Nat) :
    ¬Hit (Heard r mask) j := by
  have a (i : Nat) (h : Heard r mask i) :
      i%120=10 ∨ i%120=20 ∨ i%120=40 ∨ i%120=50 ∨ i%120=74 ∨
      i%120=80 ∨ i%120=100 ∨ i%120=114 := by
    have e := (u i).mp (by rw [Nat.zero_add];exact h.1)
    have g := h.2
    rw [mask,decide_eq_true_eq] at g
    omega
  rintro ⟨d,e,l,b,c,f⟩
  have h := a _ b
  have g := a _ c
  have k := a _ f
  rcases l with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Four
