import Rule30.PentaMirrorBrakePosts

/-! Index the sites between successive reflections. Only two
spacings alternate from the first stop onwards. -/
namespace Rule30.Penta.Mirror.Roll
set_option Elab.async false
set_option maxRecDepth 4096


open Brake (jump)

def zone (D N i : Nat) :=
  let m := 2*((i-place D N 0)/jump D)
  if i<place D N (m+1) then m else m+1

def covers (D N i k : Nat) := place D N k≤i ∧ i<place D N (k+1)

variable {D N i k : Nat} (g : Good D N)
include g

theorem order {k n : Nat} (l : k≤n) : place D N k≤place D N n := by
  induction n with
  | zero => simp [show k=0 by omega]
  | succ n ih =>
    by_cases a : k=n+1
    · simp [a]
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (Brake.farther g _))

theorem stretch (k : Nat) :
    let a := place D N (k+1)-place D N k
    34768≤a ∧ length k≤2*a+24 := by
  have e := (speed g k).2.2
  have := large g
  unfold length at *
  dsimp only at *
  omega

theorem assigned (l : place D N 0≤i) : covers D N i (zone D N i) := by
  let u := (i-place D N 0)/jump D
  have b : 0<jump D := by have := large g;unfold jump;omega
  have y : jump D*u+(i-place D N 0)%jump D=i-place D N 0 := Nat.div_add_mod _ _
  have r := Nat.mod_lt (i-place D N 0) b
  have lower : place D N (2*u)≤i := by
    rw [←Nat.zero_add (2*u),(Brake.grid g 0 u).1]
    omega
  have upper : i<place D N (2*u+1+1) := by
    rw [show 2*u+1+1=2*u+2 by omega,(Brake.two g _).1,←Nat.zero_add (2*u),
      (Brake.grid g 0 u).1]
    omega
  change covers D N i (if i<place D N (2*u+1) then 2*u else 2*u+1)
  split
  · exact ⟨lower,by assumption⟩
  exact ⟨Nat.le_of_not_gt (by assumption),upper⟩

theorem one (e : covers D N i k) : zone D N i=k := by
  have h := assigned g (Nat.le_trans (order g (Nat.zero_le k)) e.1)
  rcases Nat.lt_trichotomy (zone D N i) k with l|l|l
  · exact False.elim (Nat.not_lt.mpr (Nat.le_trans (order g l) e.1) h.2)
  · exact l
  exact False.elim (Nat.not_lt.mpr (Nat.le_trans (order g l) h.1) e.2)

theorem nextZone (l : place D N 0≤i) :
    zone D N (i+jump D)=zone D N i+2 := by
  apply one g
  have e := assigned g l
  unfold covers
  rw [(Brake.two g _).1,show zone D N i+2+1=zone D N i+1+2 by omega,
    (Brake.two g _).1]
  exact ⟨Nat.add_le_add_right e.1 _,Nat.add_lt_add_right e.2 _⟩

end Rule30.Penta.Mirror.Roll
