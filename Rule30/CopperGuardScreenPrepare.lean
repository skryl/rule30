import Rule30.CopperGuardScreen

/-!
Combining two arithmetic progressions. The low multiplier
flattens a whole vector of phases over the input interval.
The high multiplier selects one phase according to a residue.
Large upper digits then have no effect on this selected bit.
-/
namespace Rule30.Copper.GuardScreen
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open GuardBobbin (Q cycle)

def rise (k r a : Nat) := 2^(k+1-r-25*a)

theorem shifted (k r a : Nat) (g : 25*a+r≤k+1) :
    rise k r a*Q^a=V k r := by
  rw [rise,Q,V,←Nat.pow_mul,←Nat.pow_add,Nat.sub_add_cancel (by omega)]

theorem legal (k r h a p d : Nat) (g : 25*h+r+2≤k+1) (l : a<h)
    (o : p%4=1) (b : p<Q^h) (f : d<2^r) :
    (p+rise k r a*d)%4=1 ∧ p+rise k r a*d<cycle k := by
  constructor
  · let j := k+1-r-25*a-2
    rw [rise,show k+1-r-25*a=2+j by unfold j;omega,Nat.pow_add _ 2,
      show 2^2=4 from rfl,Nat.mul_assoc,Nat.add_mul_mod_self_left,o]
  have x : p<2^(k+1) := by
    rw [Q,←Nat.pow_mul] at b
    exact Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega))
  have y : rise k r a*d<2^(k+1) := by
    rw [←scale k r (by omega)]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left f (Nat.two_pow_pos _))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [cycle];omega

theorem adjust (k r s a p j d i : Nat) (g : 25*a+r≤k+1) :
    s+V k r*j+(p+rise k r a*d)*(Q^a*i)=s+Q^a*p*i+V k r*(j+d*i) := by
  rw [Nat.add_mul,←shifted k r a g]
  simp only [Nat.mul_add]
  ac_rfl

theorem periodic (c : Clock) (k r s j d i : Nat) (l : r≤k+1) :
    lane c k r s (j+d*i)=lane c k r s (j+d*(i%modulus r)) := by
  rw [←residue _ _ _ _ _ l,←residue _ _ _ _ (j+d*(i%modulus r)) l,
    Nat.add_mod j,Nat.add_mod j (d*(i%modulus r)),Nat.mul_mod_mod]

def Ready (c : Clock) (k r m u a p t : Nat) :=
  ∀ i≤u, i%modulus r≤m →
    (GuardBobbin.raw c k (p*(t+Q^a*i))=true ↔ i%modulus r=0)

theorem prepare (m lo : Nat) (A : Nat → Nat) :
    ∃ r h, lo≤r ∧ ∀ (c : Clock) (k : Nat), 25*h+r+2≤k+1 →
      ∃ a p t, a<h ∧ p%4=1 ∧ p<cycle k ∧ t<cycle k ∧ Ready c k r m (A r) a p t := by
  obtain ⟨r,u,f⟩ := isolate m lo
  obtain ⟨h,b⟩ := flat (A r) r
  refine ⟨r,h,u,?_⟩
  intro c k g
  have l : r≤k+1 := by omega
  obtain ⟨s,a,p,x,o,v,y⟩ := b c k l
  obtain ⟨j,d,n,z,w⟩ := f c k s l
  obtain ⟨a1,a2⟩ := legal _ _ _ _ _ _ g x o v n
  let P := p+rise k r a*d
  obtain ⟨t,q,inv⟩ := GuardBobbin.inverse P (k+1+1) (s+V k r*j) a1
  rw [Nat.pow_succ 2 (k+1)] at inv
  refine ⟨a,P,t%cycle k,x,a1,a2,Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide)),?_⟩
  intro i e b
  rw [GuardBobbin.scale c k P _ _ _ inv,show P=p+rise k r a*d from rfl,
    adjust _ _ _ _ _ _ _ _ (by omega),←lane,y _ e,periodic _ _ _ _ _ _ _ l]
  by_cases a : i%modulus r=0
  · rw [a,Nat.mul_zero,Nat.add_zero,z];simp
  rw [w _ (by omega) b];simp [a]

end Rule30.Copper.GuardScreen
