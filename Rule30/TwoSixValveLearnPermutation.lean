import Rule30.TwoSixValveLearnStates

/-!
A repeated optimal detector is a permutation clock. At a fixed
absolute tick the bijection from phases to states may vary freely
with the ambient row. Every transition still has a unique firing
input, and is a cyclic shift under these successive bijections.
-/
namespace Rule30.Two.Six.Valve.Learn.Lower
open Ray.Field (Board Calibrated)

/-- Repeated returns from every permitted private restart. -/
def Repeats {σ : Type} (d : Device σ) (P B : Nat) :=
  ∀ a, B≤a → ∀ k, (d.run a k).2=true ↔ P∣k

variable {B w a : Nat} {d : Device (List Bool)}

theorem Repeats.exact (g : Repeats d (2^w) B) (l : B≤a) : Exact d (2^w) a := by
  intro b e k f t
  rw [g _ (by omega)]
  exact ⟨fun h => Nat.le_antisymm t (Nat.le_of_dvd f h),fun x => x.symm ▸ Nat.dvd_refl _⟩

def Fixed (d : Device (List Bool)) (w : Nat) := ∀ a k, (d.run a k).1.length=w

theorem reset (g : Repeats d (2^w) B) (f : Fixed d w) (l : B≤a) :
    (d.run a (2^w)).1=(d.run (a+2^w) 0).1 := by
  have ex := g.exact (show B≤a+1 by omega)
  obtain ⟨i,b,s⟩ := full ex (fun _ _ => f _ _) _ (f a (2^w))
  unfold snap at s
  have u := identical (by omega) s i
  have y := (g (a+1+i) (by omega) (2^w-1-i+i+1)).mpr (by
    rw [show 2^w-1-i+i+1=2^w by omega]
    exact Nat.dvd_refl _)
  rw [u] at y
  have e := (g a l _).mp y
  rw [Nat.add_assoc,←Nat.dvd_add_iff_right (Nat.dvd_refl _)] at e
  have t : 2^w≤i+1 := Nat.le_of_dvd (by omega) e
  rw [show a+1+i=a+2^w by omega,show 2^w-1-i=0 by omega] at s
  exact s.symm

/-- A representation-independent form of the optimal transition law.
Input i at tick a+P−1 emits exactly when i=0, then maps to i−1
cyclically in the next tick's coordinate system. -/
theorem shift (g : Repeats d (2^w) B) (f : Fixed d w) (l : B≤a)
    {i : Nat} (b : i<2^w) :
    d.step (a+2^w) (snap d (2^w) a i)=
      (snap d (2^w) (a+1) (if i=0 then 2^w-1 else i-1),decide (i=0)) := by
  have v : d.step (a+2^w) (snap d (2^w) a i)=d.run (a+i) (2^w-1-i+1) := by
    rw [Device.run,show a+i+(2^w-1-i)+1=a+2^w by omega]
    rfl
  rw [v]
  apply Prod.ext
  · by_cases p : i=0
    · rw [if_pos p,p,Nat.add_zero,show 2^w-1-0+1=2^w by omega,reset g f l]
      unfold snap
      rw [show a+1+(2^w-1)=a+2^w by omega,Nat.sub_self]
    rw [if_neg p]
    unfold snap
    rw [show a+1+(i-1)=a+i by omega,show 2^w-1-(i-1)=2^w-1-i+1 by omega]
  · apply Bool.eq_iff_iff.mpr
    simp only [g.exact l (a+i) (by omega) (2^w-1-i+1) (by omega) (by omega),
      decide_eq_true_eq]
    omega

theorem detector_repeats {s : Board} (h : Calibrated s) (w B : Nat) :
    Repeats (detector (Pipe.live s (s.tap (w-1))) w) (2^w) B := by
  intro a _ k
  rw [observed]
  exact clock_exact h _ _ _

theorem physical_shift {s : Board} (h : Calibrated s) (w a : Nat)
    {i : Nat} (b : i<2^w) :
    let d := detector (Pipe.live s (s.tap (w-1))) w
    d.step (a+2^w) (snap d (2^w) a i)=
      (snap d (2^w) (a+1) (if i=0 then 2^w-1 else i-1),decide (i=0)) := by
  exact shift (detector_repeats h w 0) (optimal h w 0).2.1 (Nat.zero_le _) b

end Rule30.Two.Six.Valve.Learn.Lower
