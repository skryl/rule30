import Rule30.TrackChimeFrostFlightOnlineResult

/-! On any Boolean ray that complements at displacement 2F,
there is a two-sample phase with 00 here, 11 two F later, and a
change one F later. This search is independent of the input. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def flips (p : Nat → Bool) (F : Nat) := ∀t,p (t+2*F)=(!p t)
def changeAt (p : Nat → Bool) (t : Nat) := p t ^^ p (t+1)
def chosen (p : Nat → Bool) (F t : Nat) :=
  (!p t) && (!p (t+1)) && changeAt p (t+F)

variable {p : Nat → Bool} {F : Nat}

theorem changePeriod (h : flips p F) (t : Nat) :
    changeAt p (t+2*F)=changeAt p t := by
  rw [changeAt,changeAt,h,show t+2*F+1=t+1+2*F by omega,h]
  cases p t <;> cases p (t+1) <;> rfl

theorem skew (h : flips p F) : ∃t,t<F ∧ changeAt p t≠changeAt p (t+F) := by
  apply Classical.byContradiction
  intro bad
  have e (t : Nat) (l : t≤F) : (p t ^^ p (t+F))=(p 0 ^^ p F) := by
    induction t with
    | zero => rw [Nat.zero_add]
    | succ t ih =>
      have z : changeAt p t=changeAt p (t+F) := by
        exact Classical.byContradiction (fun m => bad ⟨t,by omega,m⟩)
      rw [changeAt,changeAt] at z
      rw [←ih (by omega),show t.succ+F=t+F+1 by omega]
      cases a : p t <;> cases b : p (t+1) <;> cases c : p (t+F) <;>
        cases d : p (t+F+1) <;> simp [a,b,c,d] at *
  have z := e F (Nat.le_refl _)
  rw [show F+F=0+2*F by omega,h] at z
  cases a : p F <;> cases b : p 0 <;> simp [a,b] at z

theorem oriented (h : flips p F) :
    ∃t,t<2*F ∧ changeAt p t=false ∧ changeAt p (t+F)=true := by
  obtain ⟨a,l,z⟩ := skew h
  cases e : changeAt p a
  · exact ⟨a,by omega,e,by cases y : changeAt p (a+F) <;> simp_all⟩
  refine ⟨a+F,by omega,?_,?_⟩
  · cases y : changeAt p (a+F) <;> simp_all
  rw [show a+F+F=a+2*F by omega,changePeriod h,e]

theorem existsPhase (h : flips p F) : ∃t,t<4*F ∧ chosen p F t=true := by
  obtain ⟨a,l,e,z⟩ := oriented h
  have q : p (a+1)=p a := by
    cases b : p a <;> cases c : p (a+1) <;> simp [changeAt,b,c] at *
  cases b : p a
  · exact ⟨a,by omega,by simp [chosen,b,q,z]⟩
  refine ⟨a+2*F,by omega,?_⟩
  rw [chosen,h,show a+2*F+1=a+1+2*F by omega,h,
    show a+2*F+F=a+F+2*F by omega,changePeriod h,q,b,z];rfl

def phase (p : Nat → Bool) (F : Nat) := Odometer.first (chosen p F) (4*F)

theorem picked (h : flips p F) :
    phase p F<4*F ∧ chosen p F (phase p F)=true := by
  obtain ⟨a,l,z⟩ := existsPhase h
  have s := Odometer.first_spec (chosen p F) (4*F)
  have g : phase p F≤a := by
    by_cases y : a<phase p F
    · have x := s.2.1 _ y
      rw [z, Odometer.blank] at x;contradiction
    omega
  refine ⟨by omega,?_⟩
  cases y : chosen p F (phase p F)
  · have : phase p F=4*F := s.2.2 y
    omega
  rfl

end Rule30.TrackChime.Frost.Flight.Stencil
