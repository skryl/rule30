import Rule30.TransitJunctionProgram

/-!
The exact state space is three literal gate inputs and an unbounded
natural number. A carry into H requires both operands high and the
fresh output low. The rank gives an explicit conjugacy to increment.
-/
namespace Rule30.Transit.Junction
open Panel

structure State where
  u : Data
  h : Nat
  deriving DecidableEq

namespace State
variable (q : State) (f : Test)

def bit := q.u.d ^^ f q.u.a q.u.b
def carry := !q.bit f && q.u.a && q.u.b
def rank := 8*q.h+4*q.u.b.toNat+2*q.u.a.toNat+(!q.bit f).toNat

def step : State :=
  let d := !q.bit f
  let a := q.u.a ^^ d
  let b := q.u.b ^^ (d && q.u.a)
  ⟨⟨a,b,d ^^ f a b⟩,q.h+(q.carry f).toNat⟩

def number (n : Nat) : State := ⟨input f n,n/8⟩

theorem load : input f (q.rank f)=q.u := (complete f q.u q.h).1
theorem digit : odd (q.rank f)= !q.bit f := (complete f q.u q.h).2.1
theorem quotient : q.rank f/8=q.h := (complete f q.u q.h).2.2

theorem restored : number f (q.rank f)=q := by
  rw [number,q.load,q.quotient]

theorem unique (s : State) (h : q.rank f=s.rank f) : q=s := by
  rw [← q.restored f,h,s.restored]

private theorem digits (n : Nat) :
    8*(n/8)+4*(high n).toNat+2*(mid n).toNat+(odd n).toNat=n := by
  have k (u : Nat) : (odd u).toNat=u%2 := by
    by_cases l : u%2=1
    · simp [odd,l]
    simp [odd,show u%2=0 by omega]
  rw [high,mid,k,k,k]
  omega

theorem complete_rank (n : Nat) : (number f n).rank f=n := by
  simp only [rank,number,bit,input]
  simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Bool.not_not]
  exact digits n

theorem increment : (q.step f).rank f=q.rank f+1 := by
  simp only [step,rank,carry,bit,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  generalize (q.u.d ^^ f q.u.a q.u.b)=c
  cases q.u.a <;> cases q.u.b <;> cases c <;> simp <;> omega

theorem sent (n : Nat) : (number f n).bit f= !odd n := by simp [number,bit,input]

theorem next (n : Nat) : (number f n).step f=number f (n+1) := by
  apply State.unique _ f
  rw [increment,complete_rank,complete_rank]

def iter (n : Nat) := number f (q.rank f+n)

theorem zero : q.iter f 0=q := q.restored f

theorem later (n : Nat) : q.iter f (n+1)=(q.iter f n).step f := by
  rw [iter,iter,← Nat.add_assoc,next]

theorem valid : q.carry f=true ↔ q.rank f%8=7 := by
  unfold carry rank
  generalize q.bit f=d
  cases q.u.a <;> cases q.u.b <;> cases d <;> simp <;> omega

theorem upper (k : Nat) :
    2^(3+k) ∣ q.rank f+1 ↔ q.carry f=true ∧ 2^k ∣ q.h+1 := by
  rw [Nat.pow_add,q.valid,← q.quotient f]
  change 8*2^k ∣ q.rank f+1 ↔ _
  generalize q.rank f=n
  have div : 8 ∣ n+1 ↔ n%8=7 := by rw [Nat.dvd_iff_mod_eq_zero];omega
  constructor
  · intro h
    have m := div.mp (Nat.dvd_trans (Nat.dvd_mul_right 8 (2^k)) h)
    refine ⟨m,?_⟩
    rw [show n+1=8*(n/8+1) by omega] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8) h
  rintro ⟨a,b⟩
  rw [show n+1=8*(n/8+1) by omega]
  exact Nat.mul_dvd_mul_left _ b

end State
end Rule30.Transit.Junction
