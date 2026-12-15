import Rule30.ForwardLoomStride

/-! One length-dependent ordinary contact time, with all candidate
strobe counts represented by odd factors congruent to one mod four. -/
namespace Rule30.SparseTag.Sync
open Duel (plan raw expanded leftBlock tag)
open Rotor.Front.Pair.Compass.Queue (launch formula)
open ForwardLoom.Weights (strobes)

def candidate (s k : Nat) (b : Bool) := strobes (Duel.size s 0) k b
def product (s : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => product s k*(candidate s k false*candidate s k true)
def common (s : Nat) := 3*product s (s+1)
def factor (m n : Nat) (b : Bool) := common (m+n)/(plan m n b).age

theorem candidateAge (m n : Nat) (b : Bool) : candidate (m+n) m b=(plan m n b).age := by
  rw [candidate,show Duel.size (m+n) 0=Duel.size m n from rfl,ForwardLoom.Weights.age]

theorem residue (m n : Nat) (b : Bool) : (plan m n b).age%4=3 := by
  have l : (2:Nat)≤(plan m n b).address := by
    change 2≤3*(Duel.size m n+3)
    omega
  have a : 4 ∣ launch 0 (raw m n b)+(plan m n b).age := by
    rw [Duel.arrival]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Rotor.Front.Pair.Compass.Queue.aligned ..)
  have t : ∃ w,raw m n b=false::w := by
    rw [expanded,leftBlock]
    cases b <;> exact ⟨_,rfl⟩
  obtain ⟨w,z⟩ := t
  rw [z,formula,Rotor.Front.Pair.Compass.Queue.body] at a
  simp only [Bool.toNat_false,Nat.pow_zero,Nat.one_mul] at a
  omega

private theorem both (s k : Nat) (h : k≤s) (b : Bool) : candidate s k b%4=3 := by
  rw [show s=k+(s-k) by omega,candidateAge,residue]

theorem unit (s k : Nat) (h : k≤s+1) : product s k%4=1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [product,Nat.mul_mod,ih (by omega),Nat.mul_mod (candidate s k false),
      both s k (by omega),both s k (by omega)]

theorem cycle (s : Nat) : common s%4=3 := by
  rw [common,Nat.mul_mod,unit _ _ (by omega)]

private theorem divides (s m k : Nat) (b : Bool) (h : m<k) :
    candidate s m b ∣ product s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [product]
    by_cases l : m<k
    · exact Nat.dvd_mul_right_of_dvd (ih l) _
    have e : m=k := by omega
    subst m
    apply Nat.dvd_mul_left_of_dvd
    cases b
    · exact Nat.dvd_mul_right ..
    exact Nat.dvd_mul_left ..

theorem multiple (m n : Nat) (b : Bool) :
    factor m n b*(plan m n b).age=common (m+n) := by
  rw [factor,Nat.div_mul_cancel]
  rw [←candidateAge]
  exact Nat.dvd_mul_left_of_dvd (divides _ _ _ _ (by omega)) _

private theorem normalized (u v w : Nat) (l : u*v=w) (a : v%4=3) (c : w%4=3) :
    u%4=1 := by
  rw [←l,Nat.mul_mod,a] at c
  omega

theorem four (m n : Nat) (b : Bool) : factor m n b%4=1 :=
  normalized _ _ _ (multiple m n b) (residue m n b) (cycle (m+n))

theorem odd (m n : Nat) (b : Bool) : factor m n b%2=1 := by
  have a := four m n b
  omega

end Rule30.SparseTag.Sync
