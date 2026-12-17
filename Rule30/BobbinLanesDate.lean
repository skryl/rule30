import Rule30.BobbinLanesShow

/-!
If the instruction sequence has a periodic tail, the test lane
has a finite reporting deadline. A family starting from 1100
attains the three-period bound.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

variable {x : Row} {p : Program} {n m s : Nat} {i : Value}

theorem earlier (r : Repeats p (n+m) s) (h : s%3=0)
    {k : Nat} (a : Hit p n i k) : ∃ j≤m+s,Hit p n i j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : k≤m+s
    · exact ⟨_,q,a⟩
    have d : 0<s := r.1
    have b := (lane (by omega)).mp a
    have l : 0<k-s := by omega
    apply ih (k-s) (by omega)
    rw [lane l]
    have z := r.2 (n+(k-s)) (by omega)
    rw [show n+(k-s)+s=n+k by omega] at z
    have f := Nat.add_mod (offset i+(k-s)) s 3
    rw [show offset i+(k-s)+s=offset i+k by omega,h,Nat.add_zero,Nat.mod_mod] at f
    exact ⟨f.symm.trans b.1,z.symm.trans b.2⟩

theorem triple (r : Repeats p (n+m) s) : Repeats p (n+m) (3*s) := by
  refine ⟨by have := r.1;omega,fun k l => ?_⟩
  rw [show k+3*s=k+s+s+s by omega,r.2 _ (by omega),r.2 _ (by omega),r.2 _ l]

theorem bounded (g : Station.Ready x p n i) (r : Repeats p (n+m) s) (d : s%3=0) :
    detector.eventually x ↔ detector.fires (run x (anchor (m+s+2))) := by
  constructor
  · intro e
    refine (atTick g _).mpr ⟨_,rfl,?_⟩
    by_cases a : i=4
    · exact .inl a
    by_cases b : i=2
    · exact .inr (.inl ⟨b,by omega⟩)
    have v : Viable i := ⟨b,a⟩
    obtain ⟨k,h⟩ := ((eventually g).mp e).resolve_left (fun z => z v)
    obtain ⟨j,l,q⟩ := earlier r d h
    exact .inr (.inr ⟨v,j,by omega,q⟩)
  exact fun h => ⟨_,h⟩

theorem deadline (g : Station.Ready x p n i) (r : Repeats p (n+m) s) :
    detector.eventually x ↔ detector.fires (run x (anchor (m+3*s+2))) :=
  bounded g (triple r) (by omega)

def pulse (s : Nat) : Program := fun k => decide (k%s=0)

theorem repeats (s : Nat) (d : 0<s) : Repeats (pulse s) 0 s := by
  refine ⟨d,fun k _ => ?_⟩
  rw [pulse,pulse,Nat.add_mod_right]

theorem cleanPulse (d : 0<s) (h : s%3≠0) : Clear (pulse s) 0 5 (3*s) := by
  intro j l u
  cases j with
  | zero => simp [Hit,nominal,Interrupt,pulse] at u
  | succ k =>
    rw [lane (by omega),show offset 5=0 by decide,Nat.zero_add,
      pulse,decide_eq_true_eq] at u
    obtain ⟨m,e⟩ := Nat.dvd_of_mod_eq_zero u.2
    have z : s*m<s*3 := by rw [←e,Nat.mul_comm s 3];exact l
    have f := (Nat.mul_lt_mul_left d).mp z
    have a := u.1
    rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with q|q|q <;>
      rw [q] at e <;> omega

theorem attained (g : Station.Ready x (pulse s) 0 5)
    (d : 0<s) (h : s%3≠0) (t : Nat) :
    detector.fires (run x t) ↔ ∃ r,t=anchor (3*s+2+r) := by
  apply first g (by decide) (cleanPulse d h)
  rw [lane (by omega),show offset 5=0 by decide,Nat.zero_add,
    pulse,decide_eq_true_eq]
  exact ⟨by omega,Nat.mul_mod_left _ _⟩

end Rule30.ForwardLoom.Bobbin.Lanes
