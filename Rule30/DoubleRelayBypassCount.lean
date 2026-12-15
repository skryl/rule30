import Rule30.DoubleRelayBypassVisit

/-!
For D=(2k+1)·2^a, the low a digits are zero and the next is one.
Every one of the a internal exact-return entries has its direction
selected by the same first physical X-zero bit. The odd remainder
returns to the common test at k on either side.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (Stage gap slots up span parity result Prefix)
open RelayRuler (extent padding)
open Choice.Index (tag)

def groups (k a : Nat) := (2*k+1)*2^a

theorem twice (k a : Nat) : groups k (a+1)=2*groups k a := by
  rw [groups,groups,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 2]

theorem bigger (k a : Nat) : k<groups k a := by
  induction a with
  | zero => rw [groups,Nat.pow_zero,Nat.mul_one];omega
  | succ a ih => rw [twice];omega

theorem more {i a : Nat} (k : Nat) (l : i<a) : groups k i<groups k a := by
  induction a with
  | zero => contradiction
  | succ a ih =>
    rw [twice]
    by_cases b : i=a
    · subst i;have := bigger k a;omega
    have := ih (by omega)
    omega

theorem digit {k : Nat} (p : 0<k) (a : Nat) : parity (groups k a)=(!parity k) := by
  induction a with
  | zero => rw [groups,Nat.pow_zero,Nat.mul_one,RelayBits.unequal _ p]
  | succ a ih => rw [twice,RelayBits.even,ih]

theorem ladder (k : Nat) {i a : Nat} (l : i≤a) : Prefix (groups k a) (groups k i) := by
  induction a with
  | zero =>
    rw [show i=0 by omega]
    exact .first (Nat.lt_of_le_of_lt (Nat.zero_le _) (bigger k 0))
  | succ a ih =>
    by_cases b : i=a+1
    · subst i;exact .first (Nat.lt_of_le_of_lt (Nat.zero_le _) (bigger k _))
    apply Prefix.deeper
    rw [twice,show 2*groups k a/2=groups k a by omega];exact ih (by omega)

theorem kinds {k a j : Nat} (l : k≤j) (q : Prefix (groups k a) j) :
    j=k ∨ ∃ i≤a, j=groups k i := by
  induction a with
  | zero =>
    cases q with
    | first => exact Or.inr ⟨0,by decide,rfl⟩
    | deeper h =>
      have b := h.bounds
      rw [groups,Nat.pow_zero,Nat.mul_one] at b
      exact Or.inl (by omega)
  | succ a ih =>
    cases q with
    | first => exact Or.inr ⟨a+1,by omega,rfl⟩
    | deeper h =>
      rw [twice,show 2*groups k a/2=groups k a by omega] at h
      rcases ih h with e|⟨i,b,r⟩
      · exact Or.inl e
      exact Or.inr ⟨i,by omega,r⟩

theorem normal {k : Nat} (p : 0<k) (a : Nat) :
    Prefix (groups k a) k ∧ mode (groups k a) k=false := by
  have t := ladder k (show 0≤a by omega)
  have f : groups k 0=2*k+1 := by simp [groups]
  rw [f] at t
  have q := t.child (by omega)
  have u := child t
  rw [show (2*k+1)/2=k by omega] at q u
  exact ⟨q,u.trans (decide_eq_false (by omega))⟩

theorem dense (k : Nat) {i a : Nat} (l : i<a) :
    mode (groups k a) (groups k i)=true := by
  have u := child (ladder k (show i+1≤a by omega))
  rw [twice,show 2*groups k i/2=groups k i by omega,decide_eq_true (by omega)] at u
  exact u

theorem residual (k a : Nat) : gap 0 (groups k a)=groups k a := by simp [gap]

theorem bit {k : Nat} (p : 0<k) (a : Nat) (g : Bool) :
    result 0 (groups k a) g=(!parity k) := by
  have h := bigger k a
  rw [result,Stage.final,Stage.side,Stage.magnitude,residual,digit p,if_neg (by omega),
      decide_eq_false (by omega),Bool.false_xor]

def delay (d w : Nat) := 1040*(2*d-2*w)

def moments (k d : Nat) : Nat → List Nat
  | 0 => [delay d k]
  | i+1 => delay d (groups k i)::moments k d i

theorem includes (k d i t : Nat) :
    t∈moments k d i ↔ t=delay d k ∨ ∃ j<i, t=delay d (groups k j) := by
  induction i with
  | zero => simp [moments]
  | succ i ih =>
    rw [moments,List.mem_cons,ih]
    constructor
    · rintro (p|p|⟨j,l,e⟩)
      · exact Or.inr ⟨i,by omega,p⟩
      · exact Or.inl p
      exact Or.inr ⟨j,by omega,e⟩
    rintro (p|⟨j,l,e⟩)
    · exact Or.inr (Or.inl p)
    by_cases b : j=i
    · subst j;exact Or.inl e
    exact Or.inr (Or.inr ⟨j,by omega,e⟩)

theorem ordered (k d i : Nat) (l : groups k i≤d) :
    (moments k d i).Pairwise (· < ·) ∧ (moments k d i).length=i+1 := by
  induction i with
  | zero => simp [moments]
  | succ i ih =>
    rw [twice] at l
    have q := ih (by omega)
    rw [moments,List.pairwise_cons,List.length_cons,q.2]
    refine ⟨⟨?_,q.1⟩,rfl⟩
    intro t p
    rw [includes] at p
    rcases p with rfl|⟨j,h,rfl⟩
    · have := bigger k i;unfold delay;omega
    have := more k h;unfold delay;omega

def schedule (k a : Nat) (e : Bool) := moments k (groups k a) (if e then 0 else a)

theorem distinct (k a : Nat) (e : Bool) :
    (schedule k a e).Pairwise (· < ·) ∧ (schedule k a e).length=(if e then 1 else a+1) := by
  unfold schedule
  cases e
  · exact ordered k _ a (by omega)
  exact ordered k _ 0 (by
    by_cases h : a=0
    · subst a;omega
    exact Nat.le_of_lt (more k (by omega)))

end Rule30.Two.RelayBypass
