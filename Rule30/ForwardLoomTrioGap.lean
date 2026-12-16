import Rule30.ForwardLoomTrio

/-! Within the gap bounds, a separation of ten is recognizable
by the residue of the number of intervening lows modulo four. -/
namespace Rule30.ForwardLoom.Trio
open Spur (Bits residue)
set_option Elab.async false

def Recent (b : Bits) (k i : Nat) := b i=true ∧ i<k ∧ ∀j,i<j → j<k → b j=false
def armed (b : Bits) (k : Nat) := ∃i,b i=true ∧ Recent b k (i+10)
def triple (b : Bits) (i : Nat) := b i=true ∧ b (i+10)=true ∧ b (i+20)=true
def seen (b : Bits) (k : Nat) := ∃i,i+20<k ∧ triple b i

variable {b : Bits} {k i j : Nat}

theorem Recent.latest (u : Recent b k i) (a : j<k) (h : b j=true) : j≤i := by
  apply Nat.le_of_not_lt;intro e
  have n := u.2.2 j (by omega) a
  simp_all only [Bool.true_eq_false,Bool.false_eq_true]

theorem Recent.low (u : b k=false) : Recent b (k+1) i ↔ Recent b k i := by
  constructor
  · rintro ⟨h,a,v⟩
    have : i≠k := by rintro rfl;simp_all only [Bool.true_eq_false,Bool.false_eq_true]
    exact ⟨h,by omega,fun j d e => v j d (by omega)⟩
  rintro ⟨h,a,v⟩
  refine ⟨h,by omega,fun j d e => ?_⟩
  by_cases g : j=k
  · rwa [g]
  exact v j d (by omega)

theorem Recent.high (u : b k=true) : Recent b (k+1) i ↔ k=i := by
  constructor
  · intro h
    have := h.latest (Nat.lt_succ_self k) u
    have := h.2.1
    omega
  rintro rfl
  exact ⟨u,by omega,by intros;omega⟩

theorem history (b : Bits) (k : Nat) :
    ((∀i,i<k → b i=false) ∧ lag b k=k+6) ∨ ∃i,Recent b k i ∧ lag b k+i+1=k := by
  induction k with
  | zero => exact .inl ⟨by intros;omega,rfl⟩
  | succ k ih =>
    rw [lag]
    cases h : b k with
    | true => exact .inr ⟨k,(Recent.high h).mpr rfl,by simp⟩
    | false =>
      rw [if_neg (by decide)]
      rcases ih with ⟨f,z⟩ | ⟨i,a,v⟩
      · refine .inl ⟨fun i l => ?_,by omega⟩
        by_cases g : i=k
        · rwa [g]
        exact f i (by omega)
      exact .inr ⟨i,(Recent.low h).mpr a,by omega⟩

theorem separated (s : Spaced b) (e : i<k) (u : b i=true) (v : b k=true) :
    i+7≤k := by
  rcases history b k with ⟨f,_⟩ | ⟨j,a,d⟩
  · have := f i e;simp_all only [Bool.true_eq_false,Bool.false_eq_true]
  have := a.latest e u
  have := (s.2 k v).1
  omega

theorem ten (s : Spaced b) (v : b k=true) :
    residue (lag b k)=1 ↔ ∃i,b i=true ∧ k=i+10 := by
  obtain ⟨l,h⟩ := s.2 k v
  have e : residue (lag b k)=1 ↔ lag b k=9 := by
    rw [Fin.ext_iff]
    change lag b k%4=1 ↔ _
    omega
  rw [e]
  rcases history b k with ⟨f,g⟩ | ⟨j,a,d⟩
  · constructor
    · intro u
      rcases s.1 with h|h|h
      · have := f 0 (by omega);simp_all only [Bool.true_eq_false,Bool.false_eq_true]
      · have := f 1 (by omega);simp_all only [Bool.true_eq_false,Bool.false_eq_true]
      have := h k;simp_all only [Bool.true_eq_false,Bool.false_eq_true]
    rintro ⟨i,u,q⟩
    have := f i (by omega);simp_all only [Bool.true_eq_false,Bool.false_eq_true]
  constructor
  · intro u; exact ⟨j,a.1,by omega⟩
  rintro ⟨i,u,q⟩
  have le := a.latest (show i<k by omega) u
  rcases Nat.eq_or_lt_of_le le with z|z
  · omega
  have := separated s z u a.1
  have := separated s a.2.1 a.1 v
  omega

theorem immediately (s : Spaced b) (u : b i=true) (v : b (i+10)=true) :
    Recent b (i+10) i := by
  refine ⟨u,by omega,fun j d e => ?_⟩
  cases g : b j with
  | false => rfl
  | true =>
    have := separated s d u g
    have := separated s e g v
    omega

theorem armed_low (u : b k=false) : armed b (k+1) ↔ armed b k := by
  simp only [armed,Recent.low u]

theorem armed_high (s : Spaced b) (u : b k=true) :
    armed b (k+1) ↔ residue (lag b k)=1 := by
  simp only [armed,Recent.high u,ten s u]

theorem already (b : Bits) (k : Nat) :
    seen b (k+1) ↔ seen b k ∨ ∃i,k=i+20 ∧ triple b i := by
  constructor
  · rintro ⟨i,l,e⟩
    rcases Nat.lt_or_eq_of_le (show i+20≤k by omega) with a|a
    · exact .inl ⟨i,a,e⟩
    exact .inr ⟨i,a.symm,e⟩
  rintro (⟨i,l,e⟩|⟨i,l,e⟩) <;> exact ⟨i,by omega,e⟩

theorem seen_low (u : b k=false) : seen b (k+1) ↔ seen b k := by
  rw [already]
  refine or_iff_left ?_
  rintro ⟨i,rfl,e⟩
  have := e.2.2
  simp_all only [Bool.true_eq_false,Bool.false_eq_true]

theorem seen_high (s : Spaced b) (v : b k=true) :
    seen b (k+1) ↔ seen b k ∨ armed b k ∧ residue (lag b k)=1 := by
  rw [already,ten s v]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,rfl,u,h,g⟩
    exact ⟨⟨i,u,immediately s h g⟩,i+10,h,rfl⟩
  rintro ⟨⟨i,u,h⟩,j,w,rfl⟩
  have a := immediately s w v
  have g := a.latest h.2.1 h.1
  have f := h.latest a.2.1 a.1
  have e : j=i+10 := by omega
  subst j
  exact ⟨i,rfl,u,h.1,v⟩

end Rule30.ForwardLoom.Trio
