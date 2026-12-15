import Rule30.DoubleScheduleMaskBounds
import Rule30.DoubleScheduleDecode

/-!
The two zero intervals can be moved independently. Each spans at
most two or five commands, respectively. Their intersection contains
at most one command, even if both counters start at zero.
-/
namespace Rule30.Double.State

theorem atTime_shift (s : State) (i j t : Int) :
    (s.shift i j).atTime t=(s.atTime t).shift i j :=
  Mask.atTime_shift Mask.base s i j t

theorem delay_atTime (s : State) (m n t : Int) :
    (s.delay m n).atTime t=(s.atTime t).delay m n := Mask.delay_atTime Mask.base s m n t

theorem delay_b (s : State) (m n t : Int) :
    ((s.delay m n).atTime t).b=(s.atTime (t-32*m)).b := Mask.delay_b Mask.base s m n t

theorem delay_c (s : State) (m n t : Int) :
    ((s.delay m n).atTime t).c=(s.atTime (t-32*n)).c := Mask.delay_c Mask.base s m n t

theorem delay_parity (s : State) (m n t : Int) :
    let x := (s.delay m n).atTime t
    let y := s.atTime t
    x.a=y.a ∧ x.b%2=y.b%2 ∧ x.c%2=y.c%2 := Mask.delay_parity Mask.base s m n t

private theorem strict (s : State) : (s.atTime 5).c < s.c := by
  have small : ∀ a : Fin 16, ∀ p : Bool,
      (iterateSource next ⟨a,p.toNat,0⟩ 5).c < 0 := by decide +kernel
  have e : (s.p.toNat:Int)+2*(s.b/2)=s.b := by
    by_cases h : s.b%2=1 <;> simp [p,h] <;> omega
  have r : (⟨s.a,s.p.toNat,0⟩ : State).shift (s.b/2) s.c=s := by simp [shift,e]
  have h := small s.a s.p
  rw [← r,atTime_shift]
  rw [← atTime_nat,show (↑(5:Nat):Int)=5 by decide] at h
  simp only [shift]
  omega

theorem dwell (s : State) :
    s.lastB ≤ s.firstB+1 ∧ s.lastC ≤ s.firstC+4 := by
  refine ⟨(Mask.dwell Mask.base s).1,?_⟩
  have c := (s.c_interval.2 s.firstC).mpr ⟨Int.le_refl _,s.c_interval.1⟩
  have hc := strict (s.atTime s.firstC)
  rw [atTime_add,c] at hc
  have := s.c_interval.2 (s.firstC+5)
  omega

theorem dwell_sharp :
    let s : State := ⟨3,18,0⟩
    s.firstB=19 ∧ s.lastB=20 ∧ s.firstC=0 ∧ s.lastC=4 := by
  let s : State := ⟨3,18,0⟩
  have h : (s.atTime 19).b=0 ∧ (s.atTime 20).b=0 ∧
      (s.atTime 0).c=0 ∧ (s.atTime 4).c=0 := by decide +kernel
  rw [s.b_interval.2,s.b_interval.2,s.c_interval.2,s.c_interval.2] at h
  have := s.dwell
  change s.firstB=19 ∧ s.lastB=20 ∧ s.firstC=0 ∧ s.lastC=4
  omega

theorem joint_unique {s : State} {i j : Int}
    (hi : (s.atTime i).tag=3) (hj : (s.atTime j).tag=3) : i=j :=
  Mask.joint_unique (m:=Mask.base) (by decide) hi hj

private theorem isolated (t : Int) :
    let s : State := ⟨2,0,0⟩
    ((s.atTime t).b=0 ↔ t=0) ∧ ((s.atTime t).c=0 ↔ t=0) := by
  let s : State := ⟨2,0,0⟩
  have h : (s.atTime (-1)).b≠0 ∧ (s.atTime (-1)).c≠0 ∧
      (s.atTime 0).b=0 ∧ (s.atTime 0).c=0 ∧
      (s.atTime 1).b≠0 ∧ (s.atTime 1).c≠0 := by
    rw [show (-1:Int)=0-1 by decide,atTime_pred,atTime_zero,atTime_one]
    decide
  simp only [ne_eq,s.b_interval.2,s.c_interval.2] at h
  change ((s.atTime t).b=0 ↔ t=0) ∧ ((s.atTime t).c=0 ↔ t=0)
  rw [s.b_interval.2,s.c_interval.2]
  omega

theorem pulse_zeros (m n t : Int) :
    (((pulse m n).atTime t).b=0 ↔ t=32*m) ∧
    (((pulse m n).atTime t).c=0 ↔ t=32*n) := by
  have e : pulse m n = (⟨2,0,0⟩ : State).delay m n := by simp [pulse,delay]
  rw [e,delay_b,delay_c,(isolated _).1,(isolated _).2]
  omega

theorem pulse_tag (m n t : Int) :
    ((pulse m n).atTime t).tag =
      (if t=32*m then 1 else 0) + (if t=32*n then 2 else 0) := by
  simp only [tag,(pulse_zeros m n t).1,(pulse_zeros m n t).2]

theorem pulse_joint (m n : Int) :
    (pulse m n).jointAtOrAfter 0=true ↔ m=n ∧ 0 ≤ m := by
  rw [jointAtOrAfter_iff]
  constructor
  · rintro ⟨t,h,z⟩
    rw [tag_three,(pulse_zeros m n t).1,(pulse_zeros m n t).2] at z
    omega
  · intro h
    refine ⟨32*m,by omega,?_⟩
    rw [tag_three,(pulse_zeros m n _).1,(pulse_zeros m n _).2]
    omega

end Rule30.Double.State
