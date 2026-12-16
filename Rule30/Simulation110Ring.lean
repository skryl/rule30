import Rule30.Simulation110Capacity

/-!
Rule 110 with periodic boundary conditions. The cells of the logical
ring are supplied once as a finite word. The proof puts no periodicity
or locality condition on the common physical exterior.
-/
namespace Rule30.Simulation110

open ForwardLoom.Braid.Scan (rule110 step110)

def repeatRow (n : Nat) (x : Row) : Row := fun i => x (i % n)

def RingAgrees (n : Nat) (x y : Row) : Prop :=
  step110 (repeatRow n x) = step110 (repeatRow n y)

def rotate (n : Nat) (a : Int) (x : Row) : Row := fun i =>
  if 0 ≤ i ∧ i < n then x ((i+a) % n) else false

variable {m n : Nat} {x y : Row}

theorem rotate_supported (n : Nat) (a : Int) (x : Row) : Supported n (rotate n a x) := by
  intro i e
  rw [rotate,if_neg (by omega)]

theorem repeat_rotate (h : 0 < n) (x : Row) (a i : Int) :
    repeatRow n (rotate n a x) i = repeatRow n x (i+a) := by
  rw [repeatRow,rotate,if_pos,Int.emod_add_emod]
  · rfl
  · exact ⟨Int.emod_nonneg i (by omega),Int.emod_lt_of_pos i (by omega)⟩

theorem rotate_inj (h : 0 < n) (a : Int) (l : Supported n x) (r : Supported n y)
    (e : rotate n a x = rotate n a y) : x = y := by
  funext i
  by_cases inside : 0 ≤ i ∧ i < n
  · have z := congrArg (fun q => repeatRow n q (i-a)) e
    change repeatRow n (rotate n a x) (i-a) = repeatRow n (rotate n a y) (i-a) at z
    rw [repeat_rotate h,repeat_rotate h,Int.sub_add_cancel,repeatRow,repeatRow,
      Int.emod_eq_of_lt inside.1 inside.2] at z
    exact z
  · exact (l i (by omega)).trans (r i (by omega)).symm

theorem Fits.ends (p : Fits n x) (h : 0 < n) : x (n-1) = true := by
  have e := congrFun p.2 (n-1)
  rw [step110,Int.sub_add_cancel,p.1 n (.inr (by omega)),ones,decide_eq_true (by omega)] at e
  have same (a b : Bool) : rule110 a b false = b := by cases a <;> cases b <;> decide +kernel
  rw [same] at e
  exact e

/-- A tiling also wraps correctly. Site zero is low, so its left neighbor
cannot affect its update. At the last site the wrapped right input is low. -/
theorem Fits.ring (p : Fits n x) (h : 0 < n) :
    step110 (repeatRow n x) = fun _ => true := by
  funext i
  let j := i % (n:Int)
  have l : 0 ≤ j := Int.emod_nonneg i (by omega)
  have r : j < n := Int.emod_lt_of_pos i (by omega)
  have move : step110 (repeatRow n x) i = step110 (repeatRow n x) j := by
    simp only [step110,repeatRow,j,Int.emod_add_emod,Int.emod_emod,Int.emod_sub_emod]
  have next : repeatRow n x (j+1) = x (j+1) := by
    by_cases z : j+1=(n:Int)
    · rw [z,repeatRow,Int.emod_self,p.1 0 (.inl (by omega)),p.1 n (.inr (by omega))]
    · rw [repeatRow,Int.emod_eq_of_lt (by omega) (by omega)]
  have e := congrFun p.2 j
  rw [step110,ones,decide_eq_true ⟨l,r⟩] at e
  rw [move,step110,next,show repeatRow n x j=x j from congrArg x (Int.emod_eq_of_lt l r)]
  by_cases z : j=0
  · have same (a b : Bool) : rule110 a false b = b := by cases a <;> cases b <;> decide +kernel
    rw [p.1 j (.inl (by omega)),same] at e ⊢
    exact e
  rw [repeatRow,Int.emod_eq_of_lt (by omega) (by omega)]
  exact e

theorem Fits.rotated (p : Fits n x) (h : 0 < n) (a : Int) :
    step110 (repeatRow n (rotate n a x)) = fun _ => true := by
  funext i
  rw [step110,repeat_rotate h,repeat_rotate h,repeat_rotate h,
      show i-1+a=i+a-1 by omega,show i+1+a=i+a+1 by omega]
  exact congrFun (p.ring h) (i+a)



/-- The three disjoint cases start with 0, 10, or 11. For 0 we use
an ordinary tiling, for 10 rotate a tiling right one place, and for
11 rotate a tiling starting in 011 left one place. -/
def ringWords (m k : Nat) : Row :=
  if k < count (m+3) then words (m+3) k
  else if k < 2*count (m+3) then rotate (m+3) (-1) (words (m+3) (k-count (m+3)))
  else rotate (m+3) 1 (tile 3 (words m (k-2*count (m+3))))

def perrin (m : Nat) : Nat := 2*count (m+3)+count m

theorem ring_good {i : Nat} (hi : i < perrin m) :
    Supported (m+3) (ringWords m i) ∧
    step110 (repeatRow (m+3) (ringWords m i)) = fun _ => true := by
  unfold perrin at hi
  unfold ringWords
  split
  · have p := coalesces (m+3) i (by assumption)
    exact ⟨p.support,p.ring (by omega)⟩
  split
  · have p := coalesces (m+3) (i-count (m+3)) (by omega)
    exact ⟨rotate_supported _ _ _,p.rotated (by omega) _⟩
  · have p := prepend (d:=3) (coalesces m (i-2*count (m+3)) (by omega)) (.inr rfl)
    exact ⟨rotate_supported _ _ _,p.rotated (by omega) _⟩

private theorem rightHead (p : Fits (m+3) x) :
    rotate (m+3) (-1) x 0 = true ∧ rotate (m+3) (-1) x 1 = false := by
  have a : ((0:Int)+(-1)) % (↑(m+3:Nat)) = ↑(m+3:Nat)-1 := by
    rw [← Int.add_emod_self (a:=(0:Int)+(-1)) (b:=↑(m+3:Nat)),
      Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  constructor
  · rw [rotate,if_pos (by omega),a,p.ends (by omega)]
  · rw [rotate,if_pos (by omega),Int.emod_eq_of_lt (by omega) (by omega),
      show (1:Int)+(-1)=0 by rfl,p.1 0 (.inl (by omega))]

private theorem leftHead (x : Row) :
    rotate (m+3) 1 (tile 3 x) 0 = true ∧ rotate (m+3) 1 (tile 3 x) 1 = true := by
  constructor <;> rw [rotate,if_pos (by omega),Int.emod_eq_of_lt (by omega) (by omega),
    tile,if_neg (by omega),if_pos (by omega)]

theorem ring_ne {i j : Nat} (l : i < j) (h : j < perrin m) :
    ringWords m i ≠ ringWords m j := by
  unfold perrin at h
  intro e
  unfold ringWords at e
  split at e
  · have p := coalesces (m+3) i (by assumption)
    split at e
    · have := distinct _ i j (by assumption) (by assumption) e
      omega
    have a := p.1 0 (.inl (by omega))
    split at e
    · have q := coalesces (m+3) (j-count (m+3)) (by omega)
      rw [e,(rightHead q).1] at a
      contradiction
    · rw [e,(leftHead _).1] at a
      contradiction
  split at e
  · have p := coalesces (m+3) (i-count (m+3)) (by omega)
    rw [if_neg (by omega)] at e
    split at e
    · have q := coalesces (m+3) (j-count (m+3)) (by omega)
      have b := rotate_inj (by omega) _ p.support q.support e
      have := distinct _ _ _ (by omega) (by omega) b
      omega
    · have a := (rightHead p).2
      rw [e,(leftHead _).2] at a
      contradiction
  rw [if_neg (by omega),if_neg (by omega)] at e
  have p := coalesces m (i-2*count (m+3)) (by omega)
  have q := coalesces m (j-2*count (m+3)) (by omega)
  have b := rotate_inj (n:=m+3) (by omega) _
    (prepend (d:=3) p (.inr rfl)).support (prepend (d:=3) q (.inr rfl)).support e
  have c := tailEq (d:=3) p q (by decide) b
  have := distinct _ _ _ (by omega) (by omega) c
  omega


theorem Return.ring {t g : Nat} {d : Int}
    (p : Return (m+3) t d g (RingAgrees (m+3))) :
    perrin m ≤ 2^(g+history t d) := by
  apply p.family (ringWords m)
  · exact fun _ h => (ring_good h).1
  · exact fun _ _ l h => ring_ne l h
  · intro i j l h
    exact (ring_good (i:=i) (m:=m) (by omega)).2.trans (ring_good h).2.symm

theorem Return.ringRate {t g : Nat} {d : Int}
    (p : Return (m+3) t d g (RingAgrees (m+3))) :
    2*(m+3) ≤ 5*(g+history t d)+3 := by
  have a := p.ring
  unfold perrin at a
  cases z : g+history t d with
  | zero =>
    rw [z,Nat.pow_zero] at a
    have b := powerBound (m+1)
    have h : count (m+1+2)=0 := by
      rw [show m+1+2=m+3 by omega]
      omega
    rw [h] at b
    have k : 0 < 2^(2*(m+1+1)) := Nat.pow_pos (by decide)
    omega
  | succ k =>
    rw [z,Nat.pow_succ] at a
    have h : count (m+1+2) ≤ 2^k := by
      rw [show m+1+2=m+3 by omega]
      omega
    have := capacityRate h
    omega

theorem ringExceeds256 (n : Nat) : 256 < perrin (n+17) := by
  match n with
  | 0 | 1 | 2 => decide +kernel
  | k+3 =>
    have a := ringExceeds256 k
    have l (m : Nat) : perrin m ≤ perrin (m+3) := by
      unfold perrin
      conv => rhs; lhs; rhs; rw [count]
      conv => rhs; rhs; rw [count]
      omega
    rw [show k+3+17=k+17+3 by omega]
    exact Nat.lt_of_lt_of_le a (l _)

/-- The observed timing of the four-cell ring cannot support a clean,
same-width return on every start for rings of twenty or more cells. -/
theorem Return.five (p : Return n 5 (-3) 0 (RingAgrees n)) : n ≤ 19 := by
  by_cases h : n ≤ 19
  · exact h
  obtain ⟨m,rfl⟩ : ∃ m, n=m+17+3 := ⟨n-20,by omega⟩
  have a : perrin (m+17) ≤ 256 := p.ring
  have := ringExceeds256 m
  omega

end Rule30.Simulation110
