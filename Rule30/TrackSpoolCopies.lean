import Rule30.TrackSpoolFront

/-! Unaided fanout of one physical switch to arbitrarily many
separate dual-rail pairs on a single row. The new pair is the
westbound gate. All older pairs recur simultaneously farther east.
Times are very large and only depend on the number of copies. -/
namespace Rule30.TrackSpool.Front
open Window
set_option Elab.async false
set_option maxHeartbeats 1200000

def initial (z : Int) (b : Bool) := setAt (Pulse.base z) (z-2) b
def East (x : Row) (j : Int) := ∀ i,j<i → x i=Pulse.base j i
def age : Nat → Nat
  | 0 => 1
  | n+1 => age n+2^(40*age n+3)
def stamp (n : Nat) := 30*age n
def depth (n : Nat) := 40*age n+2
def base (z : Int) (n : Nat) := z+↑(stamp n)
def edge (z : Int) (n : Nat) := z-10*↑(age n)
def site (z : Int) (n i : Nat) := base z n-↑(depth i)
def hold (n : Nat) := 30*2^(depth n+1)
def row (z : Int) (b : Bool) (n : Nat) := run (initial z b) (stamp n)

variable {x : Row} {z j : Int} {b : Bool} {m n i : Nat}

theorem installed (z : Int) (b : Bool) : Port (initial z b) z b ∧ East (initial z b) z := by
  constructor
  · apply switched (v:=true)
    constructor
    · intro i _
      rw [Pulse.atSite,Pulse.base,Pulse.base]
      apply decide_eq_decide.mpr
      omega
    · rw [Pulse.atSite,Pulse.base,decide_eq_true (by omega)]
    · rw [Pulse.atSite,Pulse.base,decide_eq_true (by omega)]
    left
    simp only [Pulse.atSite,Pulse.base,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  intro i l
  rw [initial,setAt,if_neg (by omega)]

theorem eastStep (g : East x j) (t : Nat) (l : t%5=0) : East (run x t) (j+t) := by
  intro i a
  rw [downstream g _ _ a,Pulse.travel,Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  omega

theorem returns (g : East x j) (d : Nat) (p : Int) (l : p<↑d) :
    run x (30*2^d) (j+↑(30*2^d:Nat)-p)=x (j-p) := by
  have e := eastStep g 30 (by decide)
  have k (r : Int) (h : r<0) : Cascade.frame x j (0+30) r=Cascade.frame x j 0 r := by
    rw [Cascade.frame,Cascade.frame,Nat.zero_add,e _ (by omega),run,
      g _ (by omega),Pulse.base,Pulse.base]
    apply decide_eq_decide.mpr
    omega
  simpa only [Cascade.frame,Nat.zero_add,Int.natCast_zero,Int.add_zero,run] using
    Cascade.repeat_from_tail x j 0 30 k d 0 p l

theorem grows (n : Nat) : age n<age (n+1) := by
  rw [age];exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem positive (n : Nat) : 0<age n := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (grows n)

theorem ordered (l : i<n) : age i<age n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i;exact grows _
    exact Nat.lt_trans (ih (by omega)) (grows _)

theorem spaced (z : Int) (n : Nat) (l : i<m) : site z n m+3<site z n i := by
  have a := ordered l
  unfold site depth
  omega

theorem compare (l : i≤n) : depth i≤depth n := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · rw [e];exact Nat.le_refl _
  have a := ordered e
  unfold depth
  omega

theorem tick (n : Nat) : stamp (n+1)=stamp n+hold n := by
  rw [stamp,age,Nat.mul_add];rfl

theorem latest (z : Int) (n : Nat) : site z n n=edge z n-2 := by
  unfold site base stamp depth edge
  omega

theorem five (n : Nat) : stamp n%5=0 := by unfold stamp;omega

theorem east (z : Int) (b : Bool) (n : Nat) : East (row z b n) (base z n) :=
  eastStep (installed z b).2 _ (five _)

theorem front (z : Int) (b : Bool) (n : Nat) : At (row z b n) (edge z n) b := by
  have h := repeatGate (installed z b).1 (5*age n) (by have := positive n;omega)
  rw [show 6*(5*age n)=stamp n by unfold stamp;omega,
    show z-2*↑(5*age n:Nat)=edge z n by unfold edge;omega] at h
  exact h

theorem contact {n : Nat} (g : At x (edge z n) b) :
    x (site z n n)=b ∧ x (site z n n+3)=(!b) := by
  have a := g.value
  have d := g.inverse
  simp only [Pulse.atSite] at a d
  rw [latest,show edge z n-2=edge z n+ -2 by omega,
    show edge z n+ -2+3=edge z n+1 by omega]
  exact ⟨a,d⟩

theorem kept (g : East x (base z n)) (l : i≤n) (p : Int) (h : 0≤p) :
    run x (hold n) (site z (n+1) i+p)=x (site z n i+p) := by
  have u := compare l
  have a := returns g (depth n+1) (↑(depth i)-p) (by omega)
  unfold site base
  rw [tick,show z+↑(stamp n+hold n:Nat)-↑(depth i)+p=
      base z n+↑(30*2^(depth n+1):Nat)-(↑(depth i)-p) by unfold base hold;omega,
    show z+↑(stamp n)-↑(depth i)+p=base z n-(↑(depth i)-p) by unfold base;omega]
  exact a

theorem copies (z : Int) (b : Bool) (l : i≤n) :
    row z b n (site z n i)=b ∧ row z b n (site z n i+3)=(!b) := by
  induction n with
  | zero =>
    have h : i=0 := by omega
    subst i
    exact contact (front _ _ _)
  | succ n ih =>
    by_cases p : i=n+1
    · subst i;exact contact (front _ _ _)
    have m : i≤n := by omega
    have h := kept (east z b n) m 0 (by decide)
    simp only [Int.add_zero] at h
    rw [show row z b (n+1)=run (row z b n) (hold n) from by rw [row,row,tick,run_add],
      h,kept (east z b n) m 3 (by decide)]
    exact ih m

end Rule30.TrackSpool.Front
