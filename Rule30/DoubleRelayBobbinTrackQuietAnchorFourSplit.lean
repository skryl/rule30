import Rule30.DoubleRelayBobbinTrackQuietAnchorFourRank
import Rule30.Odometer

/-! An anti-periodic bit has a one-corner exception on a
rectangle whose two sides are one and a divisor of half
the anti-period. The search uses only the reference clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false


def Flip (f : Nat → Bool) (p : Nat) := ∀ i,f (i+p)= !f i
def mixed (d : Nat) (f : Nat → Bool) (i : Nat) := f i ^^ f (i+d)
def good (d : Nat) (f : Nat → Bool) (i : Nat) :=
  decide (f i=true ∧ f (i+d)=true ∧ f (i+1)≠f (i+1+d))

private theorem cancel (x y z : Bool) (e : (x ^^ y)=(y ^^ z)) : x=z := by
  revert e
  cases x <;> cases y <;> cases z <;> decide

theorem rise {d p : Nat} {f : Nat → Bool} (a : Flip f p) (l : 2*d ∣ p) :
    ∃i<p,f i=f (i+d) ∧ f (i+1)≠f (i+1+d) := by
  by_cases h : ∃i<p,f i=f (i+d) ∧ f (i+1)≠f (i+1+d)
  · exact h
  have next (i : Nat) (b : i<p) (u : mixed d f i=false) :
      mixed d f (i+1)=false := by
    have t : f i=f (i+d) := by simpa [mixed] using u
    have r : f (i+1)=f (i+1+d) := Decidable.byContradiction fun e => h ⟨i,b,t,e⟩
    simp [mixed,r]
  have low (i : Nat) (u : mixed d f i=false) (m : Nat) (e : i+m≤p) :
      mixed d f (i+m)=false := by
    induction m with
    | zero => exact u
    | succ m ih => exact next (i+m) (by omega) (ih (by omega))
  have loop : mixed d f p=mixed d f 0 := by
    have x : f p= !f 0 := by simpa using a 0
    rw [mixed,mixed,x,Nat.add_comm p d,a,Nat.zero_add]
    cases f 0 <;> cases f d <;> rfl
  have flat (i : Nat) (b : i≤p) : mixed d f i=mixed d f 0 := by
    cases t : mixed d f 0
    · simpa using low 0 t i (by omega)
    cases q : mixed d f i
    · have e := low i q (p-i) (by omega)
      rw [Nat.add_sub_of_le b,loop,t] at e
      contradiction
    rfl
  have same (m : Nat) (b : 2*d*m≤p) : f (2*d*m)=f 0 := by
    induction m with
    | zero => rw [Nat.mul_zero]
    | succ m ih =>
      rw [Nat.mul_succ] at b ⊢
      rw [show 2*d*m+2*d=2*d*m+d+d by omega,←ih (by omega)]
      exact (cancel _ _ _ ((flat (2*d*m) (by omega)).trans
        (flat (2*d*m+d) (by omega)).symm)).symm
  obtain ⟨m,e⟩ := l
  have u := same m (by omega)
  have v := a 0
  rw [←e] at u
  rw [Nat.zero_add,u] at v
  cases t : f 0 <;> rw [t] at v <;> contradiction

theorem corner {d p : Nat} {f : Nat → Bool} (a : Flip f p) (l : 2*d ∣ p) :
    ∃i<2*p,good d f i=true := by
  obtain ⟨i,b,c,r⟩ := rise a l
  cases e : f i
  · refine ⟨i+p,by omega,decide_eq_true ?_⟩
    rw [show i+p+d=i+d+p by omega,show i+p+1=i+1+p by omega,
      show i+1+p+d=i+1+d+p by omega,a,a,a,a,←c,e]
    simp [r]
  exact ⟨i,by omega,decide_eq_true ⟨e,c.symm.trans e,r⟩⟩

def seek (d p : Nat) (f : Nat → Bool) := Odometer.first (good d f) (2*p)

theorem found {d p : Nat} {f : Nat → Bool} (a : Flip f p) (l : 2*d ∣ p) :
    seek d p f<2*p ∧ good d f (seek d p f)=true := by
  obtain ⟨i,b,e⟩ := corner a l
  obtain ⟨_,u,v⟩ := Odometer.first_spec (good d f) (2*p)
  have t : seek d p f≤i := by
    by_cases z : i<seek d p f
    · have g : good d f i=false := u i z
      exact False.elim (Bool.false_ne_true (g.symm.trans e))
    omega
  refine ⟨by omega,?_⟩
  cases q : good d f (seek d p f)
  · have k : seek d p f=2*p := v q
    omega
  rfl

theorem choose {d i : Nat} {f : Nat → Bool} (u : good d f i=true) (a b : Bool) :
    f (i+a.toNat+d*b.toNat)=false ↔ a=true ∧ b=f (i+1) := by
  obtain ⟨x,y,r⟩ : f i=true ∧ f (i+d)=true ∧ f (i+1)≠f (i+1+d) := of_decide_eq_true u
  have v := Bool.eq_not_of_ne (Ne.symm r)
  cases a <;> cases b <;> simp [x,y,v]
end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
