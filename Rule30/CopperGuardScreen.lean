import Rule30.CopperGuardBobbinResult

/-!
Powers of two divide the moving clock into equally spaced
observations. A progression for a vector of all these observations
makes every low offset repeat the entire observation vector.
-/
namespace Rule30.Copper.GuardScreen
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open GuardBobbin (Q cycle)

open Queue.Mask (weight colors Paint predecessor oddMultiple compact pack)
open GuardBobbin (change)

def modulus (r : Nat) := 2^r*2
def V (k r : Nat) := 2^(k+1-r)
def lane (c : Clock) (k r s j : Nat) := GuardBobbin.raw c k (s+V k r*j)

theorem scale (k r : Nat) (h : r≤k+1) : V k r*2^r=2^(k+1) := by
  rw [V,←Nat.pow_add,Nat.sub_add_cancel h]

theorem flip (c : Clock) (k r s t : Nat) {z : Nat} (h : r≤k+1) (b : z%2=1) :
    lane c k r s (t+2^r*z)=(!lane c k r s t) := by
  rw [lane,lane,Nat.mul_add,←Nat.mul_assoc,scale _ _ h,←Nat.add_assoc,GuardBobbin.change _ _ _ b]

theorem residue (c : Clock) (k r s t : Nat) (h : r≤k+1) :
    lane c k r s (t%modulus r)=lane c k r s t := by
  have e : V k r*modulus r=2^(k+1)*2 := by rw [modulus,←Nat.mul_assoc,scale _ _ h]
  conv => rhs; rw [←Nat.mod_add_div t (modulus r),lane,Nat.mul_add,
    ←Nat.mul_assoc,e,←Nat.add_assoc,Nat.mul_assoc (2^(k+1)) 2]
  rw [lane,GuardBobbin.raw,GuardBobbin.raw,GuardBatch.read,GuardBatch.read,
    ←Nat.add_assoc _ _ (2^(k+1)*_),Nat.add_right_comm _ (2^(k+1)*_),c.stride]
  simp

theorem flat (m r : Nat) :
    ∃ h, ∀ (c : Clock) (k : Nat), r≤k+1 →
      ∃ s a p, a<h ∧ p%4=1 ∧ p<Q^h ∧
        ∀ i≤m, ∀ j, lane c k r (s+Q^a*p*i) j=lane c k r s j := by
  have q : 2≤Q := by decide
  obtain ⟨h,_,g⟩ := Queue.Mask.line Q m q (2^modulus r)
  refine ⟨h,?_⟩
  intro c k l
  let f : Nat → Paint := fun i j => (lane c k r i j).toNat
  have u (i : Nat) : colors 2 (f i) := fun _ => (show ∀ b : Bool, b.toNat<2 by decide) _
  obtain ⟨s,d,z,v,w⟩ := g (fun i => pack 2 (f i) (modulus r)) (fun i => compact (u i) _)
  have small := v.less q
  obtain ⟨b,len,eq⟩ := v
  obtain ⟨a,p,e,o,b⟩ := GuardBobbin.split b (eq.symm ▸ z)
  rw [len] at e
  rw [eq] at b
  refine ⟨s,a,p,e,o,Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide : 0<Q))) (b ▸ small),?_⟩
  intro i y j
  have x : 0<modulus r := Nat.mul_pos (Nat.two_pow_pos _) (by decide)
  rw [←b,Nat.mul_comm d,←residue _ _ _ _ j l,←residue c k r s j l]
  exact (show ∀ b v : Bool, b.toNat=v.toNat → b=v by decide) _ _
    (Queue.Mask.same (u _) (u _) (w i (by omega)).2 _ (Nat.mod_lt j x))

theorem isolate (m lo : Nat) :
    ∃ r, lo≤r ∧ ∀ (c : Clock) (k s : Nat), r≤k+1 →
      ∃ t d, d<2^r ∧ lane c k r s t=true ∧
        ∀ i, 0<i → i≤m → lane c k r s (t+d*i)=false := by
  have q : 2≤(2:Nat) := by decide
  obtain ⟨h,_,g⟩ := Queue.Mask.line 2 m q 2
  let r := h+lo
  refine ⟨r,by unfold r;omega,?_⟩
  intro c k s l
  let f : Paint := fun i => (lane c k r s i).toNat
  have u : colors 2 f := fun i => (show ∀ b : Bool, b.toNat<2 by decide) _
  obtain ⟨a,d,j,v,y⟩ := g f u
  have mono (i : Nat) (z : i<m+1) : lane c k r s (a+i*d)=lane c k r s a :=
    (show ∀ b v : Bool, b.toNat=v.toNat → b=v by decide) _ _ (y _ z).2
  obtain ⟨p,b⟩ : ∃ p, ∀ i<m+1, lane c k r s (p+i*d)=true := by
    cases e : lane c k r s a
    · refine ⟨a+2^r,?_⟩
      intro i z
      rw [show a+2^r+i*d=a+i*d+2^r*1 by omega,flip _ _ _ _ _ l (by decide),mono i z,e]
      rfl
    exact ⟨a,fun i z => (mono i z).trans e⟩
  have small : d<2^r := Nat.lt_of_lt_of_le (v.less q)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  obtain ⟨u,z,e,x⟩ := oddMultiple _ d j small
  have endAt (i : Nat) (e' : i<m+1) : lane c k r s (p+(u+i)*d)=false := by
    rw [Nat.add_mul,e,Nat.add_comm (2^r*z),←Nat.add_assoc,flip _ _ _ _ _ l x,b _ e']
    rfl
  obtain ⟨i,x,y⟩ := predecessor (fun i => lane c k r s (p+i*d)) m u (b 0 (by omega)) endAt
  refine ⟨p+i*d,d,small,x,?_⟩
  intro i z a
  rw [Nat.mul_comm d,Nat.add_assoc,←Nat.add_mul]
  exact y _ z a

end Rule30.Copper.GuardScreen
