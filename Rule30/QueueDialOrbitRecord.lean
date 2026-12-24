import Rule30.QueueDialOrbitSeed

/-! At the first discrepancy inspect its own latch before setting it.
For the single-one orbit a fresh flash is exactly a positive power
of two, with no exceptional initialization interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Kite (flash past)
local notation "root" => Beacon.code.row []

theorem history (x : Row) (a z : Nat) :
    past x a (2*a+z)=true ↔ ∃u,u<a ∧ flash x u (2*u+z)=true := by
  induction a with
  | zero => simp [past]
  | succ a ih =>
    rw [past,if_neg (by omega),show 2*(a+1)+z-2=2*a+z by omega,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨u,g,f⟩|f)
      · exact ⟨u,by omega,f⟩
      exact ⟨a,by omega,f⟩
    rintro ⟨u,g,f⟩
    by_cases e : u=a
    · subst u;exact .inr f
    exact .inl ⟨u,by omega,f⟩

theorem emitted (a i k m : Nat) (g : a=2^i*(2*k+1)) :
    flash root a m=true ↔ m=2*a+Kite.depth i := by
  have f : Kite.age [] a=a := by simp [Kite.age,Kite.half,body]
  rw [Kite.emits [] a i k (f.trans g),show Kite.lead [] a=2*a by rw [Kite.lead];simp; rfl]

theorem base (m : Nat) : flash root 0 m≠true := by
  intro h
  have g := (Bool.and_eq_true_iff.mp h).1
  have y := Kite.behind [] _ _ g
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt y)
  have a := (Kite.changed [] 0 z (by omega)).mp g
  rw [show Kite.age [] 0=0 from rfl,Ruler.origin] at a;contradiction

theorem rank (a i : Nat) (g : flash root a (2*a+Kite.depth i)=true) :
    ∃k,a=2^i*(2*k+1) := by
  by_cases h : a=0
  · subst a;exact False.elim (base _ g)
  obtain ⟨j,k,e⟩ := Ruler.decompose a (by omega)
  have l := (emitted a j k _ e).mp g
  rcases Nat.lt_trichotomy i j with f|f|f
  · have := Kite.ordered f;omega
  · subst j;exact ⟨k,e⟩
  have := Kite.ordered f;omega

theorem newRay (a i k : Nat) (g : a=2^i*(2*k+1)) :
    (!past root a (2*a+Kite.depth i))=decide (k=0) := by
  have pos := Nat.two_pow_pos i
  cases k with
  | zero =>
    have n : past root a (2*a+Kite.depth i)≠true := by
      intro e
      obtain ⟨u,h,f⟩ := (history ..).mp e
      obtain ⟨j,y⟩ := rank u i f
      have := Nat.mul_le_mul_left (2^i) (show 1≤2*j+1 by omega)
      rw [Nat.mul_one] at this
      rw [show 2*0+1=1 from rfl,Nat.mul_one] at g;omega
    simp [Bool.eq_false_iff.mpr n]
  | succ k =>
    have e : 2^i<a := by
      rw [g]
      have := Nat.mul_lt_mul_of_pos_left (show 1<2*(k+1)+1 by omega) pos
      rwa [Nat.mul_one] at this
    have f := (emitted (2^i) i 0 (2*2^i+Kite.depth i) (by simp)).mpr rfl
    rw [(history ..).mpr ⟨_,e,f⟩];simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
