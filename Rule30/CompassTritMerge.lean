import Rule30.CompassTritProject

/-!
Any two ranks eventually have exactly the same future. Project
away one low binary bit, lift the meeting of the two projections,
then use at most three further commands on each side.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (label target)

theorem neighbors {n m : Nat} (e : n/2=m/2) : meets n m 3 := by
  cases a : n.testBit 2 with
  | false => exact extra (immediate e a) (by decide)
  | true =>
    obtain ⟨v,f⟩ := later e a
    have g : 2≤target n → (step n).testBit 2=false := by
      intro u;rw [Sweep.lower u,a];rfl
    cases b : (step n).testBit 2 with
    | false => exact extra (raised (immediate f b)) (by decide)
    | true =>
      have u : target n=1 := by
        by_cases p : 2≤target n
        · rw [g p] at b;contradiction
        omega
      obtain ⟨w,h⟩ := later f b
      have z := Sweep.distinct n
      change _≠target (step n) at z
      have t : (step (step n)).testBit 2=false := by
        rw [Sweep.lower (by omega : 2≤target (step n)),b];rfl
      exact raised (raised (immediate h t))

theorem restore {n m b : Nat} (p : meets (n/2) (m/2) b) : meets n m (2*b+3) := by
  obtain ⟨a,c,g,h,e⟩ := p
  obtain ⟨i,u,f⟩ := lift n a
  obtain ⟨j,v,k⟩ := lift m c
  obtain ⟨r,s,z,w,t⟩ := neighbors (f.trans (e.trans k.symm))
  exact ⟨i+r,j+s,by omega,by omega,by rw [Sweep.plus,Sweep.plus,t]⟩

theorem merge {n m d : Nat} (h : n<2^d) (g : m<2^d) : meets n m (3*(2^d-1)) := by
  induction d generalizing n m with
  | zero =>
    rw [Nat.pow_zero] at h g
    exact ⟨0,0,Nat.zero_le _,Nat.zero_le _,by rw [show n=m by omega]⟩
  | succ d ih =>
    rw [Nat.pow_succ] at h g ⊢
    have u := ih (n:=n/2) (m:=m/2) (by omega) (by omega)
    exact extra (restore u) (by have := Nat.two_pow_pos d;omega)

def bound (n m : Nat) := 3*(2^(max n.log2 m.log2+1)-1)

theorem small (n : Nat) : n<2^(n.log2+1) :=
  (Sweep.clears ..).mp fun i hi => Watched.short _ _ (by omega)

theorem meet (n m : Nat) : meets n m (bound n m) :=
  merge (Nat.lt_of_lt_of_le (small n) (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.lt_of_lt_of_le (small m) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem coalesce (n m : Nat) : ∃ i j, i≤bound n m ∧ j≤bound n m ∧
    ∀ r, label n (i+r)=label m (j+r) := by
  obtain ⟨i,j,a,b,e⟩ := meet n m
  exact ⟨i,j,a,b,fun r => by rw [Sweep.plus,Sweep.plus,e]⟩

theorem offset {n : Nat} (h : valid n) (r : Nat) (v : bound n 0≤r) :
    label n r=label 0 (moment n+r) := by
  obtain ⟨i,j,a,b,e⟩ := meet n 0
  have p := (forever h i).2
  have q := (forever initial.1 j).2
  rw [e,q,show moment 0=0 from measured (n:=0) (b:=0) (by intro i hi;simp)] at p
  rw [show r=i+(r-i) by omega,show moment n+(i+(r-i))=j+(r-i) by omega,
    Sweep.plus,Sweep.plus,e]

end Rule30.Rotor.Front.Pair.Compass.Trit
