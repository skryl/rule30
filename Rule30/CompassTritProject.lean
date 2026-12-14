import Rule30.CompassTritTransfer

/-!
A structural restriction on the single Sweep operation, including
ranks outside the ternary interpretation. Removing the low binary
bit turns each command into the same command or a single hold.
Consecutive holds are impossible.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Sweep (label target)

def meets (n m b : Nat) := ∃ i j, i≤b ∧ j≤b ∧ label n i=label m j

theorem raised {n m b : Nat} (p : meets (step n) (step m) b) : meets n m (b+1) := by
  obtain ⟨i,j,u,v,e⟩ := p
  exact ⟨i+1,j+1,by omega,by omega,e⟩

theorem extra {n m b c : Nat} (p : meets n m b) (v : b≤c) : meets n m c := by
  obtain ⟨i,j,u,w,e⟩ := p
  exact ⟨i,j,by omega,by omega,e⟩

theorem project (n : Nat) :
    ∃ i, 1≤i ∧ i≤2 ∧ label n i/2=step (n/2) := by
  by_cases h : target n=0
  · have v : 0<target (step n) := by
      have a := Sweep.distinct n
      change _≠target (step n) at a
      omega
    exact ⟨2,by decide,by decide,(down v).trans (congrArg step (shift h))⟩
  exact ⟨1,by decide,by decide,down (by omega)⟩

theorem lift (n t : Nat) : ∃ i, i≤2*t ∧ label n i/2=label (n/2) t := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ t ih =>
    obtain ⟨i,b,e⟩ := ih
    obtain ⟨r,_,p,f⟩ := project (label n i)
    exact ⟨i+r,by omega,by rw [Sweep.plus,f,e,Sweep.succ]⟩

theorem finishLow {n : Nat} (h : n.testBit 2=false) :
    ∃ i, i≤1 ∧ label n i=2*(n/2)+1 := by
  cases a : n.testBit 0
  · have e := (edge n).mpr ⟨a,h⟩
    have b := Sweep.ends (j:=0) (by have := Sweep.begins n;omega) e.symm
    rw [Nat.testBit_zero,decide_eq_false_iff_not] at a
    exact ⟨1,Nat.le_refl _,by change Sweep.step n=_;rw [b];omega⟩
  rw [Nat.testBit_zero,decide_eq_true_eq] at a
  exact ⟨0,by decide,by rw [Sweep.base];omega⟩

theorem sameBit {n m : Nat} (e : n/2=m/2) : n.testBit 2=m.testBit 2 := by
  rw [←tail n 1,←tail m 1,e]

theorem immediate {n m : Nat} (e : n/2=m/2) (h : n.testBit 2=false) : meets n m 1 := by
  obtain ⟨i,u,v⟩ := finishLow h
  obtain ⟨j,p,q⟩ := finishLow ((sameBit e).symm.trans h)
  exact ⟨i,j,u,p,by rw [v,q,e]⟩

theorem later {n m : Nat} (e : n/2=m/2) (h : n.testBit 2=true) :
    0<target n ∧ step n/2=step m/2 := by
  have u : 0<target n := by
    by_cases a : target n=0
    · rw [((edge _).mp a).2] at h;contradiction
    omega
  have v : 0<target m := by
    have w := (sameBit e).symm.trans h
    by_cases a : target m=0
    · rw [((edge _).mp a).2] at w;contradiction
    omega
  exact ⟨u,by rw [down u,down v,e]⟩

end Rule30.Rotor.Front.Pair.Compass.Trit
