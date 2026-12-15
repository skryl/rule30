import Rule30.CompassWinchCharge

/-!
A home leg has only one stop test. The displacement is later used for
the proof. A fixed integer denominator clears all fractional velocities.
The physical movement only needs the old finite remainder.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

theorem speed {C : Int} (x v : Int) (p : 0<C) (l : -C≤v) (u : v≤C) :
    -1≤(x+v)/C-x/C ∧ (x+v)/C-x/C≤1 ∧ 0≤(x+v)%C ∧ (x+v)%C<C := by
  have h := Int.ne_of_gt p
  have a := Int.ediv_le_ediv p (show x+C*(-1)≤x+v by rw [Int.mul_neg_one];omega)
  have b := Int.ediv_le_ediv p (show x+v≤x+C*1 by rw [Int.mul_one];omega)
  rw [Int.add_mul_ediv_left _ _ h] at a b
  exact ⟨by omega,by omega,Int.emod_nonneg _ h,Int.emod_lt_of_pos _ p⟩

theorem update {C : Int} (x v : Int) (p : 0<C) :
    (x+v)/C=x/C+(x%C+v)/C ∧ (x+v)%C=(x%C+v)%C := by
  have e : x+v=x%C+v+C*(x/C) := by have := Int.emod_add_ediv x C;omega
  rw [e,Int.add_mul_ediv_left _ _ (Int.ne_of_gt p),Int.add_mul_emod_self_left]
  exact ⟨Int.add_comm ..,rfl⟩

theorem origin (x C : Int) : x=0 ↔ x/C=0 ∧ x%C=0 := by
  constructor
  · intro h;simp [h]
  rintro ⟨h,g⟩
  have e := Int.emod_add_ediv x C
  rwa [h,g,Int.mul_zero,Int.add_zero,eq_comm] at e

inductive Home : Int → Nat → Prop
  | stop : Home 0 0
  | move {x : Int} {t} : x≠0 → Home (x-1) t → Home x (t+1)

theorem reaches (x : Int) (t : Nat) : Home x t ↔ x=(t:Int) := by
  constructor
  · intro f
    induction f with
    | stop => rfl
    | move _ _ ih => omega
  intro f
  induction t generalizing x with
  | zero => rw [f];exact .stop
  | succ t ih => exact .move (by omega) (ih _ (by omega))

theorem Home.unique {x : Int} {t u : Nat} (a : Home x t) (b : Home x u) : t=u := by
  have := (reaches ..).mp a
  have := (reaches ..).mp b
  omega

def Capture (v : Trident.Bank) (m : Int) (t E h : Nat) :=
  ∃ i j k, Home v.x i ∧ Home v.y j ∧ Home (m-i-j) k ∧
    t=i+j+k ∧ E=3*(i+j)+k ∧ h=j

variable {d r h E h' E' t u : Nat} {v : Trident.Bank} {m : Int}

theorem Capture.unique (a : Capture v m t E h) (b : Capture v m u E' h') :
    t=u ∧ E=E' ∧ h=h' := by
  obtain ⟨_,_,_,i,j,k,rfl,rfl,rfl⟩ := a
  obtain ⟨_,_,_,i',j',k',rfl,rfl,rfl⟩ := b
  obtain rfl := i.unique i'
  obtain rfl := j.unique j'
  obtain rfl := k.unique k'
  exact ⟨rfl,rfl,rfl⟩

theorem capture (a : h<Trestle.period d r) (b : 4*Trestle.period d r≤E) :
    Capture (settled d r h) (E-2*(Trestle.period d r:Int)) (E-2*Trestle.period d r) E h := by
  refine ⟨Trestle.period d r-h,h,E-3*Trestle.period d r,?_,?_,?_,?_,?_,rfl⟩ <;>
    (try simp only [reaches,shape]) <;> omega

end Rule30.Rotor.Front.Pair.Compass.Winch
