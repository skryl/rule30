import Rule30.CopperGuardLatticeRow

/-! A finite lift has a directly computable eventually periodic
eastern continuation. The initial deviation from the periodic tail
and the period together need at most the number of vertices. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false

variable {m : Nat} {g : Graph (Fin m)} {w : Nat → Fin m}

def roll {α : Type} (f : α → α) (s : α) : Nat → α
  | 0 => s
  | i+1 => f (roll f s i)

def EastPeriodic (x : Row) (a : Int) (b p : Nat) :=
  ∀i : Nat,b≤i → x (a+↑(i+p))=x (a+↑i)

theorem repeats (f : Fin m → Fin m) (s : Fin m) :
    ∃b p : Nat,0<p ∧ b+p≤m ∧ ∀i : Nat,b≤i → roll f s (i+p)=roll f s i := by
  obtain ⟨b,c,u,r,h⟩ := Cascade.duplicate m (fun j => (roll f s j).val)
    (fun j => (roll f s j).isLt)
  refine ⟨b,c-b,by omega,by omega,?_⟩
  intro i k
  induction i with
  | zero =>
    have e : b=0 := by omega
    subst b
    simp only [Nat.sub_zero,Nat.zero_add]
    exact Fin.ext h.symm
  | succ i ih =>
    by_cases t : i+1=b
    · rw [t,show b+(c-b)=c by omega];exact Fin.ext h.symm
    rw [show i+1+(c-b)=i+(c-b)+1 by omega,roll,roll,ih (by omega)]

theorem periodic (h : Lifts g) (r : Wall g w) (f : Fin m → Fin m)
    (e : ∀j,g.east j (f j)) (a : Int) :
    let x := seed g (roll f (w 0)) a
    Base x a 2 ∧ (∃b p : Nat,0<p ∧ b+p≤m ∧ EastPeriodic x a b p) ∧
      Ready (run x 11) a ∧ ∀j,¬Low (run x 11) a j := by
  have u : Installation g (roll f (w 0)) w :=
    ⟨h,r,fun _ => e _,rfl⟩
  obtain ⟨b,p,z,l,d⟩ := repeats f (w 0)
  refine ⟨(inserted ..).1,⟨b,p,z,l,?_⟩,u.silent a⟩
  intro i k
  rw [(inserted ..).2,(inserted ..).2,d _ k]

theorem finite (h : Lifts g) (r : Wall g w)
    (e : ∀j,∃k,g.east j k) (a : Int) :
    ∃x,Base x a 2 ∧ (∃b p : Nat,0<p ∧ b+p≤m ∧ EastPeriodic x a b p) ∧
      Ready (run x 11) a ∧ ∀j,¬Low (run x 11) a j :=
  ⟨_,periodic h r _ (fun j => Classical.choose_spec (e j)) a⟩

end Rule30.Copper.GuardLattice
