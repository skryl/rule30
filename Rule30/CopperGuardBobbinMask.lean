import Rule30.CopperGuardBobbinAge

/-!
A dyadic antiperiodic coloring of time has a pattern of a one
followed by any prescribed finite number of zeros. The stride
may be factored into a whole number of 25-cell X-block shifts
and a legal odd strobe, without replicating the input.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

open Queue.Mask (weight colors Paint predecessor oddMultiple)
open Queue.Fast (Clock)
open GuardBatch (read bias)

def raw (c : Clock) (k t : Nat) := read c k (bias c k+t)

theorem change (c : Clock) (k t : Nat) {z : Nat} (b : z%2=1) :
    raw c k (t+2^(k+1)*z)=(!raw c k t) := by
  rw [raw,raw,GuardBatch.read,GuardBatch.read,←Nat.add_assoc _ _ (2^(k+1)*_),Nat.add_right_comm,c.stride,decide_eq_true b]
  simp

def grid (c : Clock) (k e u : Nat) := raw c k (Q^e*u)

theorem shift (c : Clock) (k e r t : Nat) {z : Nat}
    (g : 25*e+r=k+1) (b : z%2=1) :
    grid c k e (t+2^r*z)=(!grid c k e t) := by
  rw [grid,grid,Nat.mul_add,←Nat.mul_assoc,Q,←Nat.pow_mul,←Nat.pow_add,g,change _ _ _ b]

theorem isolate (m : Nat) :
    ∃ h, ∀ (c : Clock) (k e R : Nat), 25*e+R=k+1 → Q^h≤2^R →
      ∃ s d, 0<d ∧ Queue.Mask.digits Q h d ∧ grid c k e s=true ∧
        ∀ i, 0<i → i≤m → grid c k e (s+i*d)=false := by
  have p : 2≤Q := by decide
  obtain ⟨h,_,g⟩ := Queue.Mask.line Q m p 2
  refine ⟨h,?_⟩
  intro c k M R H l
  let f : Paint := fun i => (grid c k M i).toNat
  have u : colors 2 f := fun i => (show ∀ b : Bool, b.toNat<2 by decide) _
  obtain ⟨a,d,j,v,r⟩ := g f u
  have mono (i : Nat) (z : i<m+1) : grid c k M (a+i*d)=grid c k M a :=
    (show ∀ b v : Bool, b.toNat=v.toNat → b=v by decide) _ _ (r _ z).2
  obtain ⟨s,b⟩ : ∃ s, ∀ i<m+1, grid c k M (s+i*d)=true := by
    cases e : grid c k M a
    · refine ⟨a+2^R,?_⟩
      intro i z
      rw [show a+2^R+i*d=a+i*d+2^R*1 by omega,shift _ _ _ _ _ H (by decide),mono i z,e]
      rfl
    exact ⟨a,fun i z => (mono i z).trans e⟩
  obtain ⟨u,z,e,y⟩ := oddMultiple _ d j (Nat.lt_of_lt_of_le (v.less p) l)
  have endAt (i : Nat) (e' : i<m+1) : grid c k M (s+(u+i)*d)=false := by
    rw [Nat.add_mul,e,Nat.add_comm (2^R*z),←Nat.add_assoc,shift _ _ _ _ _ H y,b _ e']
    rfl
  obtain ⟨i,x,y⟩ := predecessor (fun i => grid c k M (s+i*d)) m u (b 0 (by omega)) endAt
  refine ⟨s+i*d,d,j,v,x,?_⟩
  intro i z a
  rw [Nat.add_assoc,←Nat.add_mul]
  exact y _ z a

theorem split (w : Word) (l : 0<weight Q w) :
    ∃ a p, a<w.length ∧ p%4=1 ∧ weight Q w=Q^a*p := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases b
    · simp only [weight,Bool.toNat_false,Nat.zero_add] at l ⊢
      obtain ⟨a,p,e,h,f⟩ := ih (Nat.pos_of_mul_pos_left l)
      exact ⟨a+1,p,Nat.succ_lt_succ e,h,by rw [f,Nat.pow_succ',Nat.mul_assoc]⟩
    refine ⟨0,_,Nat.zero_lt_succ _,?_,by rw [Nat.pow_zero,Nat.one_mul]⟩
    rw [weight,Bool.toNat_true,show Q=33554432 by decide]
    omega

theorem inverse (p k v : Nat) (h : p%4=1) :
    ∃ t z, p*t=v+2^k*z := by
  induction k with
  | zero =>
    refine ⟨v,(p-1)*v,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,Nat.sub_mul,Nat.one_mul,Nat.add_sub_of_le]
    exact Nat.le_mul_of_pos_left _ (by omega)
  | succ k ih =>
    obtain ⟨t,z,a⟩ := ih
    by_cases b : z%2=0
    · refine ⟨t,z/2,?_⟩
      rw [a,Nat.pow_succ,Nat.mul_assoc,show 2*(z/2)=z by omega]
    refine ⟨t+2^k,(z+p)/2,?_⟩
    rw [Nat.mul_add,a,Nat.mul_comm p (2^k),Nat.add_assoc,←Nat.mul_add,
      Nat.pow_succ,Nat.mul_assoc,show 2*((z+p)/2)=z+p by omega]

theorem periodic (c : Clock) (k a t : Nat) :
    raw c k (a+t%(2^(k+1)*2))=raw c k (a+t) := by
  conv => rhs;rw [←Nat.mod_add_div t (2^(k+1)*2),←Nat.add_assoc,Nat.mul_assoc (2^(k+1)) 2]
  rw [raw,raw,GuardBatch.read,GuardBatch.read,←Nat.add_assoc _ _ (2^(k+1)*_),Nat.add_right_comm _ (2^(k+1)*_),c.stride]
  simp

end Rule30.Copper.GuardBobbin
