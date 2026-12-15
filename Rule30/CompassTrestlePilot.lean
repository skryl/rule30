import Rule30.CompassTrestleRecord

/-!
A desk labels the position and time of the pair in the proof. Only the
bank and the pair continue physically. A coast preserves the entire bank.
A successful reading leaves the next power and shade in position.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open ForwardBounce (Desk AtLevel coast)
open ForwardLocal (probe Fast)
open Queue (budget)

def Step (d : Nat) (a : Desk) (v : Bank) (b : Desk) (w : Bank) (i : Nat) :=
  ∃ m n, Run a.scene v m n b.scene w ∧ a.lag+m=b.lag ∧
    budget d a.time+n=budget d b.time ∧ w.shade.val=i

def Armed (O d : Nat) (Ready : Desk → Prop) (a : Desk) (v : Bank) :=
  Ready a ∧ 0<O+a.time ∧ ∃ j, a.lag<period d j ∧ 2^j ∣ O+a.time ∧ v=home d j a.lag

variable {O d i j k u : Nat} {a b c : Desk} {v w z : Bank} {Ready : Desk → Prop}

theorem Step.unique (f : Step d a v b w i) (g : Step d a v c z j) :
    b=c ∧ w=z ∧ i=j := by
  obtain ⟨_,_,p,r,s,t⟩ := f
  obtain ⟨_,_,q,r',s',t'⟩ := g
  obtain ⟨rfl,rfl,e,rfl⟩ := p.unique q
  have h := ForwardLocal.inject d (s.symm.trans s')
  cases b
  cases c
  exact ⟨(Desk.mk.injEq ..).mpr ⟨h,e,r.symm.trans r'⟩,rfl,t.symm.trans t'⟩

theorem divisor {s : Nat} (f : 2^j ∣ s) (g : AtLevel s k) : j≤k := by
  obtain ⟨m,rfl⟩ := g
  by_cases u : k<j
  · have h := Nat.dvd_trans (Nat.pow_dvd_pow 2 u) f
    rw [Nat.pow_succ] at h
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) h
    omega
  omega

theorem Armed.move (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : AtLevel (O+a.time) i) (e : a.time≤u) (g : AtLevel (O+u) k) (b : i≤k) :
    Armed O d Ready (coast d a u) v := by
  obtain ⟨l,p,j,h,t,q⟩ := r
  have y := Nat.le_trans (divisor t f) b
  refine ⟨s.move l f e g b,by simp only [coast];omega,j,h,?_,q⟩
  obtain ⟨m,g⟩ := g
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 y) ⟨_,g⟩

theorem Armed.run (s : Fast O d Ready) (r : Armed O d Ready a v) :
    ∃ b w i, Step d a v b w i ∧ probe d a b i ∧ Armed O d Ready b w := by
  obtain ⟨l,p,j,h,t,rfl⟩ := r
  obtain ⟨k,m,f⟩ := Ruler.decompose _ p
  have y : AtLevel (O+a.time) k := ⟨m,f⟩
  obtain ⟨b,q,u,e⟩ := s.obtainNext l y
  have x := s.early l y q
  obtain ⟨z,H⟩ := record q (show b.time=a.time+2^k by omega) x h (divisor t y)
  refine ⟨b,_,_,⟨_,_,z,?_,?_,H⟩,q,u,by rw [e];exact Nat.add_pos_left p _,k,x,?_,rfl⟩
  · have := (ForwardLocal.travel q).1
    omega
  · rw [period,←ForwardDuet.times,show b.time=a.time+2^k by omega]
  rw [e]
  exact Nat.dvd_add ⟨_,f⟩ (Nat.dvd_refl _)

theorem Armed.advance (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : Step d a v b w i) : probe d a b i ∧ Armed O d Ready b w := by
  obtain ⟨_,_,_,p,q,u⟩ := r.run s
  obtain ⟨rfl,rfl,rfl⟩ := f.unique p
  exact ⟨q,u⟩

theorem Armed.lift (s : Fast O d Ready) (r : Armed O d Ready a v)
    (f : probe d a b i) : ∃ w, Step d a v b w i ∧ Armed O d Ready b w := by
  obtain ⟨_,_,_,p,q,u⟩ := r.run s
  obtain ⟨rfl,rfl⟩ := ForwardLocal.probe_unique f q
  exact ⟨_,p,u⟩

end Rule30.Rotor.Front.Pair.Compass.Trestle
