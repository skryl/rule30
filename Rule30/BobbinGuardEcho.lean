import Rule30.BobbinGuard

/-! A launch can recur earlier on the entire eastern moving half. We
count all such times, comparing every individual tick after launch. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
set_option Elab.async false

def Echo (c : Clock) (r m n : Nat) :=
  ∀ δ i, c.tap r≤i → picture c m δ i=picture c n δ i

def count (r n : Nat) := n/2^(r+1)
def prior (r n k : Nat) := n-2^(r+1)*(k+1)

variable {c : Clock} {r m n k j : Nat}

theorem repeats (c : Clock) (m d r : Nat) :
    Echo c r m (m+d) ↔ 2^(r+1) ∣ d := by
  constructor
  · intro h
    have v : 2^r ∣ d := (c.period m d r).mp ((c.band _ _ _).mpr
      (fun i l _ => (h 0 _ (Int.le_of_lt l)).symm))
    obtain ⟨k,rfl⟩ := v
    have e : c.row (m+2^r*k) (c.tap r)=c.row m (c.tap r) :=
      (h 0 _ (Int.le_refl _)).symm
    rw [c.stride] at e
    have z : k%2≠1 := by
      intro u
      rw [decide_eq_true u,Bool.xor_true] at e
      simp at e
    refine ⟨k/2,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    congr 1
    omega
  rintro ⟨k,rfl⟩ δ i l
  rw [picture,picture,Ruler.add,Ruler.add]
  exact Ruler.same (a:=c.tap r)
    (fun i u => (c.periodic m (r+1) k i (Int.lt_of_lt_of_le (c.decrease r) u)).symm) _ _ l

theorem iffDiff (c : Clock) (r : Nat) (u : m≤n) :
    Echo c r m n ↔ 2^(r+1) ∣ n-m := by
  have e := repeats c m (n-m) r
  rwa [Nat.add_sub_of_le u] at e

theorem candidate (c : Clock) (h : k<count r n) :
    prior r n k<n ∧ Echo c r (prior r n k) n := by
  have p := Nat.two_pow_pos (r+1)
  have l : 2^(r+1)*(k+1)≤n :=
    by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le p).mp h
  have a : prior r n k<n := by
    have : 0<2^(r+1)*(k+1) := Nat.mul_pos p (Nat.succ_pos k)
    unfold prior
    omega
  exact ⟨a,(iffDiff c _ (Nat.le_of_lt a)).mpr ⟨k+1,by unfold prior;omega⟩⟩

theorem complete (l : m<n) (h : Echo c r m n) :
    ∃ k, k<count r n ∧ m=prior r n k := by
  obtain ⟨v,e⟩ := (iffDiff c _ (Nat.le_of_lt l)).mp h
  cases v with
  | zero => simp at e;omega
  | succ k =>
    refine ⟨k,(Nat.le_div_iff_mul_le (Nat.two_pow_pos (r+1))).mpr ?_,by unfold prior;omega⟩
    rw [Nat.mul_comm]
    change 2^(r+1)*(k+1)≤n
    omega

theorem decreasing (l : j<k) (h : k<count r n) : prior r n k<prior r n j := by
  have p := Nat.two_pow_pos (r+1)
  have u : 2^(r+1)*(k+1)≤n :=
    by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le p).mp h
  have := Nat.mul_lt_mul_of_pos_left (show j+1<k+1 by omega) p
  unfold prior
  omega

theorem earliest (c : Clock) (r n : Nat) :
    (¬∃ m,m<n ∧ Echo c r m n) ↔ count r n=0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_not_pos (fun p => h ⟨_,candidate c p⟩)
  rintro z ⟨_,u,e⟩
  obtain ⟨k,l,_⟩ := complete u e
  omega

theorem west (c : Clock) (j h : Nat) : c.tap (j+h)≤c.tap j := by
  cases h with
  | zero => exact Int.le_refl _
  | succ h => exact Int.le_of_lt (c.decreasing (by omega))

theorem sameRank {h : Nat} (o : Odd j n) (p : Odd k m)
    (e : Echo c (j+h) m n) : j=k := by
  have x := exactRay c o 0
  have y := exactRay c p 0
  have r := west c j h
  rcases Nat.lt_trichotomy j k with u|u|u
  · exact (x.1 ((e 0 _ r).symm.trans (y.2 _ (c.decreasing u)))).elim
  · exact u
  have a := c.decreasing u
  exact (y.1 ((e 0 _ (by omega)).trans (x.2 _ a))).elim

theorem priorOdd {h : Nat} (o : Odd j n) (l : m≤n)
    (e : Echo c (j+h) m n) : Odd j m := by
  obtain ⟨k,rfl⟩ := o
  have v := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : j+1≤j+h+1))
    ((iffDiff c _ l).mp e)
  obtain ⟨d,v⟩ := v
  rw [Nat.pow_succ,Nat.mul_assoc] at v
  have u : 2*d≤2*k+1 :=
    Nat.le_of_mul_le_mul_left (by omega) (Nat.two_pow_pos j)
  refine ⟨k-d,?_⟩
  have g : 2*k+1=2*(k-d)+1+2*d := by omega
  have z := congrArg (fun a : Nat => 2^j*a) g
  simp only [Nat.mul_add (2^j) (2*(k-d)+1)] at z
  omega

end Rule30.ForwardLoom.Bobbin.Guard
