import Rule30.CompassQueueBand

/-! The temporal word at a single moving tap distinguishes all
phases. Its first half determines the second by complementation.
A single bit at this tap cannot isolate a residue of larger
modulus, even at an arbitrarily shifted sampling date. -/
namespace Rule30.TrackQuorum.Phase
open Rotor.Front.Pair.Compass
open Queue (Panel)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def bit (q : Panel) (k s : Nat) := q.stream s (q.tap k)
def cycle (k : Nat) := 2^(k+1)

variable {q : Panel} {k r s : Nat}

theorem positive (k : Nat) : 0<cycle k := Nat.two_pow_pos _

theorem flip (q : Panel) (k s : Nat) : bit q k (s+2^k)=(!bit q k s) := by
  unfold bit
  exact Bool.eq_not_of_ne (q.cell s k).1

theorem periodic (q : Panel) (k s m : Nat) :
    bit q k (s+cycle k*m)=bit q k s := by
  unfold cycle bit
  exact q.periodic _ _ m _ (q.decreasing (Nat.lt_succ_self k))

theorem reduce (q : Panel) (k s d : Nat) :
    bit q k (s+d)=bit q k (s%cycle k+d) := by
  rw [←periodic q k (s%cycle k+d) (s/cycle k),
    Nat.add_right_comm (s%cycle k),Nat.mod_add_div]

theorem forever (h : ∀i,i<2^k → bit q k (s+i)=bit q k (r+i)) :
    ∀i,bit q k (s+i)=bit q k (r+i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<2^k
    · exact h i l
    have p := Nat.two_pow_pos k
    have e := ih (i-2^k) (by omega)
    rw [show s+i=s+(i-2^k)+2^k by omega,show r+i=r+(i-2^k)+2^k by omega,
      flip,flip,e]

theorem exactPeriod (q : Panel) (k s v : Nat)
    (h : ∀i,bit q k (s+i)=bit q k (s+v+i)) : cycle k ∣ v := by
  by_cases z : v=0
  · rw [z];exact Nat.dvd_zero _
  have u (n : Nat) : bit q k s=bit q k (s+v*n) := by
    induction n with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_right_comm]
      exact ih.trans (h (v*n))
  let d := Gray.index (v-1)
  obtain ⟨m,g⟩ := Gray.boundary (v-1)
  have e : v=2^d*(2*m+1) := by rw [←Nat.sub_add_cancel (show 1≤v by omega)];exact g
  by_cases l : d≤k
  · have w := u (2^(k-d))
    rw [e,Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le l] at w
    unfold bit at w
    rw [q.stride,decide_eq_true (by omega),Bool.xor_true] at w
    exact False.elim (by cases y : q.stream s (q.tap k) <;> rw [y] at w <;> contradiction)
  rw [e]
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _

theorem distinguish (q : Panel) (k s r : Nat) :
    (∀i,i<2^k → bit q k (s+i)=bit q k (r+i)) ↔ s%cycle k=r%cycle k := by
  constructor
  · intro h
    have order (a b : Nat) (l : a≤b) (u : ∀i,bit q k (a+i)=bit q k (b+i)) :
        a%cycle k=b%cycle k := by
      obtain ⟨m,f⟩ := exactPeriod q k a (b-a) (by rw [Nat.add_sub_of_le l];exact u)
      rw [show b=a+cycle k*m by omega,Nat.add_mul_mod_self_left]
    rcases Nat.le_total s r with a | a
    · exact order _ _ a (forever h)
    exact (order _ _ a (fun i => (forever h i).symm)).symm
  intro e i _
  rw [reduce q k s,reduce q k r,e]

theorem collision (q : Panel) (k s d : Nat) (p : 0<k) :
    ∃u,u%cycle k≠s%cycle k ∧ bit q k (u+d)=bit q k (s+d) := by
  have b : 1<2^k := Nat.one_lt_two_pow (by omega)
  have rem (m : Nat) (l : 0<m) (a : m<cycle k) :
      (s+m)%cycle k≠s%cycle k := by
    intro z
    have p₁ := Nat.mod_add_div (s+m) (cycle k)
    have p₂ := Nat.mod_add_div s (cycle k)
    by_cases h : (s+m)/cycle k≤s/cycle k
    · have := Nat.mul_le_mul_left (cycle k) h
      omega
    have v := Nat.mul_le_mul_left (cycle k) (show s/cycle k+1≤(s+m)/cycle k by omega)
    rw [Nat.mul_succ] at v
    omega
  by_cases h : bit q k (s+1+d)=bit q k (s+d)
  · exact ⟨_,rem 1 (by omega) (by unfold cycle;rw [Nat.pow_succ];omega),h⟩
  refine ⟨s+(1+2^k),rem _ (by omega) (by unfold cycle;rw [Nat.pow_succ];omega),?_⟩
  rw [show s+(1+2^k)+d=s+1+d+2^k by omega,flip,Bool.eq_not_of_ne h,Bool.not_not]

end Rule30.TrackQuorum.Phase
