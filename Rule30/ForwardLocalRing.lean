import Rule30.ForwardLocalPrime

/-!
After the first empty read, label the continuing rear signals
cyclically skip, rise, fall. Each write waits for the first
physical rise ahead, then for the immediately following fall.
The proof label k is never observed.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (budget launch)
open Pulse (Word)
open ForwardBounce (Desk Beat AtLevel level scale)

def Rise (d : Nat) (a b : Desk) := ∃ k, Beat (probe d) a (3*k+2) b

def First (d : Nat) (a x b : Desk) := Rise d a b ∧ now d x<now d b ∧
  ∀ c, Rise d a c → now d x<now d c → now d b≤now d c

def size (w : Word) (k : Nat) := scale 0 w*8^k

variable {d O i j k : Nat} {a b c x : Desk} {Ready : Desk → Prop} {w : Word}

theorem before (f : Fast O d Ready)
    (g : Beat (probe d) a i b) (h : Beat (probe d) a j c) (u : i<j) :
    now d b<now d c := by
  induction h with
  | first => omega
  | @next y z l _ v m ih =>
    by_cases e : i=l
    · subst l
      rw [g.unique f.toFollows v]
      exact ahead m
    exact Nat.lt_trans (ih (by omega)) (ahead m)

theorem First.unique (f : Fast O d Ready) (g : First d a x b) (h : First d a x c) :
    b=c := by
  have z := g.2.2 _ h.1 h.2.1
  have v := h.2.2 _ g.1 g.2.1
  obtain ⟨m,u⟩ := g.1
  obtain ⟨n,t⟩ := h.1
  by_cases e : m<n
  · have := before f u t (by omega);omega
  by_cases r : n<m
  · have := before f t u (by omega);omega
  rw [show m=n by omega] at u
  exact u.unique f.toFollows t

theorem size_factor (w : Word) (k : Nat) (m : Nat) :
    2^(level 0 w+3*k+m)=2^m*size w k := by
  rw [size,scale,Nat.pow_add,Nat.pow_add,Nat.pow_mul,show 2^3=8 from rfl,Nat.mul_comm]

theorem previous (w : Word) (u : i<k) : 8*size w i≤size w k := by
  have e := Nat.mul_le_mul_left (scale 0 w)
    (Nat.pow_le_pow_right (by decide : 0<8) (show i+1≤k from u))
  rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 8] at e
  exact e

theorem System.rise (s : System d w a Ready) (k : Nat) :
    ∃ b, Beat (probe d) a (3*k+2) b ∧ Ready b ∧ launch 0 w+b.time=32*size w k ∧
      b.lag<16*budget d (size w k) := by
  obtain ⟨y,g,v,e⟩ := s.fast.toFollows.beat s.ready s.first (3*k+1)
  have m : launch 0 w+y.time=16*size w k := by
    rw [e,Nat.pow_succ,Nat.pow_mul,show 2^3=8 from rfl,size,show 16=8*2 from rfl]
    ac_rfl
  have z := size_factor w k 4
  rw [show 2^4=16 from rfl] at z
  have u : AtLevel (launch 0 w+y.time) (level 0 w+3*k+4) := ⟨0,by rw [m,z];simp⟩
  obtain ⟨b,f,p,q⟩ := s.fast.obtainNext v u
  have r := s.fast.early v u f
  rw [z,rate] at r
  exact ⟨_,.next g f,p,by rw [q,z,m];omega,r⟩

theorem System.wait (s : System d w a Ready) (k : Nat)
    (lo : 16*budget d (size w k)≤budget d (launch 0 w)+now d x)
    (hi : budget d (launch 0 w)+now d x<32*budget d (size w k)) :
    ∃ b, First d a x b ∧ Ready b ∧ launch 0 w+b.time=32*size w k := by
  obtain ⟨b,v,r,h,_⟩ := s.rise k
  have e := total d b (launch 0 w)
  rw [h,rate] at e
  refine ⟨b,⟨⟨k,v⟩,by omega,?_⟩,r,h⟩
  rintro c ⟨i,u⟩ g
  by_cases j : i<k
  · obtain ⟨y,z,_,q,m⟩ := s.rise i
    obtain rfl := u.unique s.fast.toFollows z
    have t := within d (previous w j)
    rw [rate] at t
    have p := total d c (launch 0 w)
    rw [q,rate] at p
    omega
  by_cases j' : i=k
  · subst i
    rw [u.unique s.fast.toFollows v]
    exact Nat.le_refl _
  exact Nat.le_of_lt (before s.fast v u (by omega))

end Rule30.ForwardLocal
