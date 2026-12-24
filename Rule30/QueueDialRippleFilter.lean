import Rule30.QueueDialRippleLight

/-! To pass the even arrivals through a phase-q filter, inspect the
present color and the second earlier one. The fourth earlier color
distinguishes arrivals numbered two modulo four. Empty history
slots have their own value. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def tone (q r : Nat) : Light := some ((q+r)%3)
def label (q a : Nat) : Light := shade (2^q*a)

def pass (q : Nat) (c p : Light) : Bool :=
  decide (c≠none ∧ (c≠tone q 0 ∨ p=tone q 1))

def matchAt (q : Nat) (c p : Light) : Bool :=
  decide (c=tone q 1 ∧ p≠tone q 2)

theorem blank (q : Nat) : label q 0=none := by rw [label,Nat.mul_zero,silent]

theorem odd (q a : Nat) (g : a%2=1) : label q a=tone q 0 :=
  light _ q (a/2) (by rw [show 2*(a/2)+1=a by omega])

theorem two (q a : Nat) (g : a%4=2) : label q a=tone q 1 :=
  light _ (q+1) (a/4) (by
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*(2*(a/4)+1)=a by omega])

theorem four (q a : Nat) (g : a%8=4) : label q a=tone q 2 :=
  light _ (q+2) (a/8) (by
    rw [Nat.pow_add _ q 2,Nat.mul_assoc,show 2^2*(2*(a/8)+1)=a by omega])

theorem distinct (q : Nat) :
    tone q 0≠tone q 1 ∧ tone q 1≠tone q 2 ∧ tone q 0≠tone q 2 := by
  simp only [tone,ne_eq,Option.some.injEq];omega

theorem gate (q a : Nat) (g : 0<a) :
    pass q (label q a) (label q (a-2))=true ↔ a%2=0 := by
  obtain ⟨x,y,z⟩ := distinct q
  rw [pass,decide_eq_true_eq]
  by_cases e : a%2=0
  · obtain ⟨c,l⟩ := present (2^q*a) (Nat.mul_pos (Nat.two_pow_pos _) g)
    refine iff_of_true ⟨by rw [label,l];simp,?_⟩ e
    by_cases h : a%4=2
    · exact .inl (by rw [two _ _ h];exact Ne.symm x)
    exact .inr (two _ _ (by omega))
  rw [odd _ _ (by omega)]
  apply iff_of_false _ e
  rintro ⟨_,k|k⟩
  · contradiction
  by_cases f : a=1
  · subst a;rw [show 1-2=0 from rfl,blank] at k;contradiction
  rw [odd _ _ (by omega)] at k;exact x k

theorem mark (q a : Nat) (g : 0<a) :
    matchAt q (label q a) (label q (a-4))=true ↔ a%4=2 := by
  obtain ⟨x,y,z⟩ := distinct q
  rw [matchAt,decide_eq_true_eq]
  by_cases e : a%4=2
  · refine iff_of_true ⟨two _ _ e,?_⟩ e
    by_cases h : a<4
    · rw [show a-4=0 by omega,blank];exact nofun
    rw [two _ _ (by omega)];exact y
  apply iff_of_false _ e
  rintro ⟨k,h⟩
  by_cases f : a%2=1
  · rw [odd _ _ f] at k;exact x k
  by_cases l : a%8=4
  · rw [four _ _ l] at k;exact y k.symm
  exact h (four _ _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
