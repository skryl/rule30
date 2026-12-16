import Rule30.CopperGuardLatticeWicket

/-! Elementary graph facts for assembling and shortening closed
walks. We retain infinite paths so the data at an endpoint are
never lost. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false


def stride : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*stride n

theorem positive (m : Nat) : 0<stride m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (by omega) ih

theorem divides {k m : Nat} (l : 0<k) (e : k≤m) : k ∣ stride m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [stride]
    by_cases u : k=m+1
    · rw [u];exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

variable {α : Type} {R : α → α → Prop} {f g : Nat → α} {n : Nat}

def follow (f : Nat → α) (n : Nat) (g : Nat → α) : Nat → α :=
  fun i => if i<n then f i else g (i-n)

theorem Walk.from (h : Walk R f) (n : Nat) : Walk R (fun i => f (n+i)) :=
  fun i => h (n+i)

theorem Walk.append (h : Walk R f) (r : Walk R g) (e : f n=g 0) :
    Walk R (follow f n g) := by
  intro i
  by_cases l : i<n
  · rw [follow,if_pos l,follow]
    by_cases u : i+1<n
    · rw [if_pos u];exact h i
    rw [if_neg u,show i+1-n=0 by omega,←e,←show i+1=n by omega]
    exact h i
  rw [follow,if_neg l,follow,if_neg (by omega),show i+1-n=i-n+1 by omega]
  exact r _

theorem beginning (e : f n=g 0) : follow f n g 0=f 0 := by
  cases n with
  | zero => exact e.symm
  | succ n => exact if_pos (by omega)

theorem Walk.repeat (h : Walk R f) (l : 0<n) (e : f n=f 0) :
    Walk R (fun i => f (i%n)) := by
  intro i
  dsimp only
  rw [←Nat.mod_add_mod]
  have q := Nat.mod_lt i l
  by_cases v : i%n+1<n
  · rw [Nat.mod_eq_of_lt v]
    exact h _
  have u := h (i%n)
  rw [show i%n+1=n by omega,e] at u
  rw [show i%n+1=n by omega,Nat.mod_self]
  exact u

variable {m : Nat} {S : Fin m → Fin m → Prop} {v : Nat → Fin m}

theorem shorten (h : Walk S v) (l : 0<n) (e : v n=v 0) :
    ∃k,0<k ∧ k≤m ∧ ∃w,Walk S w ∧ w 0=v 0 ∧ w k=w 0 := by
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    by_cases u : n≤m
    · exact ⟨n,l,u,v,h,rfl,e⟩
    obtain ⟨i,j,a,b,y⟩ := Cascade.duplicate m (fun i => (v i).val)
      (fun i => (v i).isLt)
    let f := fun k => v (j+k)
    have z : v i=f 0 := Fin.ext y
    have s := h.append (h.from j) z
    have c := beginning z
    have d : follow v i f (n-j+i)=follow v i f 0 := by
      rw [c,follow,if_neg (by omega)]
      dsimp only [f]
      rw [show j+(n-j+i-i)=n by omega,e]
    obtain ⟨k,w,p,g,r,q,t⟩ := ih (n-j+i) (by omega) s (by omega) d
    exact ⟨k,w,p,g,r,q.trans c,t⟩

theorem common (h : Walk S v) (l : 0<n) (e : v n=v 0) :
    ∃w,Walk S w ∧ w 0=v 0 ∧ w (stride m)=w 0 := by
  obtain ⟨k,y,q,g,r,u,d⟩ := shorten h l e
  refine ⟨_,r.repeat y d,?_,?_⟩
  · simpa using u
  simp [Nat.mod_eq_zero_of_dvd (divides y q)]

end Rule30.Copper.GuardLattice
