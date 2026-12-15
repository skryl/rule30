import Rule30.ForwardWaveCadence

/-!
The first arrival at a deeper collision need not name its rank. At the next
arrival there has been a collision on every smaller tap. A visited bit per
collision and an incoming residue modulo three suffice to recover the type.
-/
namespace Rule30.ForwardWave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (AtLevel)

/-- Unroll the one-bit westward message in order of the tests. -/
def enabled (tests : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => decide (a=0)
  | i+1 => decide (a=i+1) || (enabled tests a i && !tests i)

theorem enabled_iff (tests : Nat → Bool) (a i : Nat) :
    enabled tests a i=true ↔ a≤i ∧ openTo tests a i := by
  induction i with
  | zero =>
    simp only [enabled,decide_eq_true_eq,Nat.le_zero]
    exact ⟨fun e => ⟨e,by subst a;exact enter⟩,And.left⟩
  | succ i ih =>
    simp only [enabled,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,ih,
      Bool.not_eq_true']
    by_cases e : a≤i
    · rw [localStep e]
      simp [e,show a≠i+1 by omega,show a≤i+1 by omega]
    by_cases g : a=i+1
    · subst a
      simp [enter]
    simp [e,g,show ¬a≤i+1 by omega]

def struck (p : Program) (w : Word) (s i : Nat) :=
  enabled (flags p w s) (first p) i && flags p w s i

/-- Whether an earlier westbound message has terminated here. The first
emission has index one. -/
def visited (p : Program) (w : Word) (i : Nat) : Nat → Bool
  | 0 => false
  | s+1 => visited p w i s || (decide (0<s) && struck p w s i)

def tally (p : Program) (w : Word) (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => tally p w s i + (if visited p w i s then 1 else 0)

def tint (p : Program) (w : Word) (s i : Nat) := tally p w s i%3

theorem tint_step (p : Program) (w : Word) (s i : Nat) :
    tint p w s (i+1)=(tint p w s i+(if visited p w i s then 1 else 0))%3 := by
  rw [tint,tally,tint,Nat.mod_add_mod]

variable {p : Program} {w : Word} {s t i j k n : Nat}
theorem marked : struck p w s i=true ↔ ∃ j, install p w j s ∧ station p j=i := by
  rw [struck,Bool.and_eq_true,enabled_iff]
  constructor
  · rintro ⟨⟨l,m⟩,h⟩
    obtain ⟨j,a⟩ := level w s
    exact ⟨j,installed.mpr a,((only a p l).mp ⟨m,h⟩).symm⟩
  rintro ⟨j,u,rfl⟩
  exact ⟨⟨reaches p j,u.1⟩,u.2⟩

theorem before : visited p w i s=true ↔ ∃ t, 0<t ∧ t<s ∧ struck p w t i=true := by
  induction s with
  | zero => simp [visited]
  | succ s ih =>
    rw [visited,Bool.or_eq_true,ih,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨u,h,l,v⟩ | ⟨h,v⟩)
      · exact ⟨u,h,by omega,v⟩
      exact ⟨s,h,by omega,v⟩
    rintro ⟨u,h,l,v⟩
    by_cases g : s=u
    · subst s;exact Or.inr ⟨h,v⟩
    exact Or.inl ⟨u,h,by omega,v⟩

theorem supported (v : visited p w i s=true) :
    ∃ j, station p j=i ∧ 2^j<launch 0 w+s := by
  obtain ⟨t,u,l,h⟩ := before.mp v
  obtain ⟨j,c,y⟩ := marked.mp h
  have := Nat.le_of_dvd (by omega : 0<launch 0 w+t) (arrives.mp c.1)
  exact ⟨j,y,by omega⟩

theorem bounded (h : ∀ k, station p k<i → visited p w (station p k) s=true → k<j) :
    tally p w s i≤j := by
  induction i generalizing j with
  | zero => simp [tally]
  | succ i ih =>
    rw [tally]
    by_cases z : visited p w i s=true
    · obtain ⟨k,e,_⟩ := supported z
      have v := h k (by omega) (by rw [e,z])
      have u : tally p w s i≤k := by
        apply ih
        intro m a _
        by_cases d : k<m
        · have := deeper p d;omega
        by_cases d : m=k
        · subst m;omega
        omega
      rw [if_pos z]
      omega
    rw [if_neg z,Nat.add_zero]
    exact ih fun k u => h k (by omega)

/-- This bounds all the extra visited bits at any given time by the bit
length of the age. It is uniform in the spatial interval counted. -/
theorem sparse (h : launch 0 w+s≤2^j) (p : Program) (i : Nat) : tally p w s i≤j := by
  apply bounded
  intro k _ u
  obtain ⟨d,e,g⟩ := supported u
  by_cases z : d<k
  · have := deeper p z;omega
  by_cases z : j≤k
  · have := Nat.le_of_dvd (Nat.two_pow_pos d) (Nat.pow_dvd_pow 2 (by omega : j≤d))
    omega
  omega

theorem monotone (h : i≤k) : tally p w s i≤tally p w s k := by
  induction k with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases u : i=k+1
    · rw [u];exact Nat.le_refl _
    rw [tally]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem tallied (u : ∀ k, k<j → visited p w (station p k) s=true) :
    tally p w s (station p j)=j := by
  apply Nat.le_antisymm
  · apply bounded
    intro k a _
    by_cases e : j<k
    · have := deeper p e;omega
    by_cases e : k=j
    · subst k;omega
    omega
  induction j with
  | zero => omega
  | succ j ih =>
    have e := deeper p (show j<j+1 by omega)
    have l := @monotone p w s (station p j+1) (station p (j+1)) e
    rw [tally,if_pos (u j (by omega))] at l
    exact Nat.le_trans (Nat.succ_le_succ (ih fun k d => u k (by omega))) l

theorem ready (u : install p w j s) (v : s+2^j≤t) (h : k<j) :
    visited p w (station p k) t=true := by
  have m := (division h).2
  have y := Nat.two_pow_pos k
  apply before.mpr
  refine ⟨s+2^k,by omega,by omega,marked.mpr ⟨k,installed.mpr ?_,rfl⟩⟩
  obtain ⟨n,l⟩ := (atMost (installed.mp u)).mpr (show k+1≤j from h)
  refine ⟨n,?_⟩
  rw [←Nat.add_assoc,l,Nat.pow_succ,Nat.mul_succ (2^k) (2*n),Nat.mul_assoc]

/-- At the first renewed arrival, use only the tint received along the
physical strip. No count of elapsed time is required. -/
theorem color (u : install p w j s) (v : s+2^j≤t) : tint p w t (station p j)=j%3 := by
  rw [tint,tallied (fun k => ready u v)]

end Rule30.ForwardWave
