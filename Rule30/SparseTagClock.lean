import Rule30.SparseTagFrames

/-!
A passive frame schedule for the sparse table. Use the padded
width alone on silent frames. The observation times leave a gap
around a population test, so that a finite reader can certify how
much of the physical row it has to inspect. This schedule has no
role in deciding when or whether the stationary alarm reports.
-/
namespace Rule30.SparseTag.Preview

def tier (a : Nat) := (a/8).log2/8
def band (a : Nat) := 8*256^tier a

theorem positive (a : Nat) : 8≤band a := by
  have h := Nat.pow_pos (n:=tier a) (by decide : 0<256)
  unfold band
  omega

theorem less (a : Nat) : a<256*band a := by
  have g := Nat.lt_log2_self (n:=a/8)
  have h : (a/8).log2+1≤8*(tier a+1) := by unfold tier;omega
  have e := Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [Nat.pow_mul,show 2^8=256 by decide,Nat.pow_succ] at e
  unfold band
  omega

theorem low (a : Nat) : band a≤max 8 a := by
  by_cases e : a/8=0
  · simp [band,tier,e];omega
  have h := Nat.pow_le_pow_right (by decide : 0<2)
    (show 8*tier a≤(a/8).log2 by unfold tier;omega)
  have v := Nat.le_trans h (Nat.log2_self_le e)
  rw [Nat.pow_mul,show 2^8=256 by decide] at v
  unfold band
  omega

theorem gap (a b : Nat) : band a≤band b ∨ 256*band b≤band a := by
  by_cases h : tier a≤tier b
  · exact .inl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))
  have z := Nat.pow_le_pow_right (by decide : 0<256)
    (show tier b+1≤tier a by omega)
  rw [Nat.pow_succ] at z
  unfold band
  omega

theorem mono {a b : Nat} (h : a≤b) : band a≤band b := by
  rcases gap a b with f|f
  · exact f
  have := positive b
  have := less b
  have := low a
  omega

def cover (a : Nat) := band (256*(a-1))

theorem fit (a : Nat) : a≤cover a ∧ 8≤cover a ∧ cover a≤256*a+8 := by
  unfold cover
  have := less (256*(a-1))
  have := low (256*(a-1))
  have := positive (256*(a-1))
  omega

theorem logLe {a b : Nat} (h : a≤b) : a.log2≤b.log2 := by
  by_cases e : a=0
  · simp [e]
  exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr (Nat.lt_of_le_of_lt h Nat.lt_log2_self))

theorem spread (n d : Nat) :
    d≤(cells n d).log2 ∧ (cells n d).log2≤n+1+3*d := by
  induction d with
  | zero =>
    simp only [cells,Nat.pow_zero,Nat.one_mul]
    have := Nat.log2_le_self (max 1 n)
    omega
  | succ d ih =>
    have e : cells n (d+1)=7*cells n d := by rw [cells,cells,Nat.pow_succ',Nat.mul_assoc]
    have u : 0<cells n d :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega : 0<max 1 n)
    rw [e]
    constructor
    · rw [Nat.le_log2 (by omega),Nat.pow_succ]
      have z := (Nat.le_log2 (by omega : cells n d≠0)).mp ih.1
      omega
    have z : (7*cells n d).log2<(cells n d).log2+1+3 := by
      rw [Nat.log2_lt (by omega),Nat.pow_add]
      have := Nat.lt_log2_self (n:=cells n d)
      omega
    omega

def need (w : Bits) := max (((data w).length+3)/4) ((w.length+1+3*deadline w.length)/256+1)
def capacity (w : Bits) := max (cover (need w)) (data w).length
def level (m : Nat) := band m.log2
def span (m : Nat) := 1+256*(level (7*m)-level m)
def age (n d : Nat) := d+256*(level (cells n d)-level (cells n 0))

theorem initial (n : Nat) : age n 0=0 := by simp [age]

theorem step (n d : Nat) :
    age n (d+1)=age n d+span (cells n d) := by
  have e : cells n (d+1)=7*cells n d := by rw [cells,cells,Nat.pow_succ',Nat.mul_assoc]
  have a : cells n 0≤cells n d := by
    unfold cells
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have b := mono (logLe a)
  have c := mono (logLe (show cells n d≤7*cells n d by omega))
  unfold age span level
  rw [e]
  omega

theorem room (w : Bits) : 8≤capacity w ∧ (data w).length≤capacity w ∧
    w.length+1+3*deadline w.length<256*capacity w := by
  have := fit (need w)
  unfold capacity need at *
  omega

theorem early (w : Bits) (d : Nat) (h : d≤deadline w.length) :
    level (cells w.length d)≤cover (need w) := by
  have e := (spread w.length d).2
  have l := low (cells w.length d).log2
  have r := fit (need w)
  have m : (w.length+1+3*deadline w.length)/256+1≤need w := Nat.le_max_right ..
  rcases gap (cells w.length d).log2 (256*(need w-1)) with a|a
  · exact a
  change 256*cover (need w)≤_ at a
  omega

theorem shortAge (w : Bits) (d : Nat) (h : level (cells w.length d)≤capacity w) :
    age w.length d≤512*capacity w := by
  have e := (spread w.length d).1
  have u : (cells w.length d).log2<256*level (cells w.length d) := less _
  unfold age
  omega

theorem times (w : Bits) (d : Nat) :
    age w.length d≤512*capacity w ∨ 16320*capacity w≤age w.length d := by
  have := early w 0 (Nat.zero_le _)
  rcases gap (cells w.length d).log2 (256*(need w-1)) with a|a
  · exact .inl (shortAge w d (Nat.le_trans a (Nat.le_max_left ..)))
  change 256*cover (need w)≤level (cells w.length d) at a
  have l : capacity w≤4*cover (need w) := by
    have := fit (need w)
    unfold capacity need at *
    omega
  right;unfold age;omega

theorem timely {w : Bits} {d : Nat} (p : prior w d) (a : Reaches (CTS.initial program w)) :
    age w.length d≤512*capacity w :=
  shortAge w d (Nat.le_trans (early w _ (Nat.le_of_lt (boundedDepth p a))) (Nat.le_max_left ..))

end Rule30.SparseTag.Preview
