import Rule30.CompassQueueSpliceTap

/-! The same Queue contacts and clearance waits after a splice.
A tap is a single physical cell with one fixed polarity bit.
Each reference band is finite and can be prepared from the seed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Splice
variable (s : Splice)

def matchesAt (x y : Row) (j : Nat) :=
  (List.range (s.distance j)).all fun d => x (s.q.source-↑d)==y (s.q.source-↑d)

def shift (j : Nat) := 2^j*(s.E+1)-s.E
def clear (j : Nat) (x : Row) := s.matchesAt x (s.row (s.shift j)) j
def read (j : Nat) (x : Row) := x (s.tap j) ^^ s.row (s.shift (j+1)) (s.tap j)
def touch (x : Row) (j : Nat) := s.clear j x=true ∧ s.read j x=true

theorem band (x y : Row) (j : Nat) :
    s.matchesAt x y j=true ↔ ∀ i>s.tap j, i≤s.q.source → x i=y i := by
  rw [matchesAt,List.all_eq_true]
  simp only [List.mem_range,beq_iff_eq,tap]
  constructor
  · intro h i a b
    have v := h (s.q.source-i).toNat (by omega)
    rwa [show s.q.source-↑(s.q.source-i).toNat=i by omega] at v
  intro h i hi
  exact h _ (by omega) (by omega)

theorem stride (t j k : Nat) :
    s.row (t+2^j*k) (s.tap j)=(s.row t (s.tap j) ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Bool.eq_not_of_ne (s.front _ j).1,ih]
    by_cases a : k%2=1
    · simp [a,show (k+1)%2≠1 by omega]
    simp [a,show (k+1)%2=1 by omega]

theorem periodic (n j k : Nat) :
    ∀ i>s.tap j, s.row (n+2^j*k) i=s.row n i := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i p
    rw [Nat.mul_succ,←Nat.add_assoc,(s.front _ j).2 i p,ih i p]

theorem period (n d j : Nat) :
    s.matchesAt (s.row (n+d)) (s.row n) j=true ↔ 2^j ∣ d := by
  rw [s.band]
  constructor
  · intro h
    by_cases z : d=0
    · rw [z];exact Nat.dvd_zero _
    let i := Gray.index (d-1)
    obtain ⟨m,e⟩ := Gray.boundary (d-1)
    have v : 2^i*(2*m+1)=d := by rw [←e,Nat.sub_add_cancel (by omega)]
    by_cases p : i<j
    · have u := h _ (s.decreasing p) (Int.le_of_lt (s.below i))
      rw [←v,s.stride,decide_eq_true (by omega),Bool.xor_true] at u
      simp at u
    rw [←v]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  rintro ⟨k,rfl⟩ i hi _
  exact s.periodic _ _ k i hi

theorem origin (j : Nat) : s.E+s.shift j=2^j*(s.E+1) := by
  have g := Nat.le_mul_of_pos_left (s.E+1) (Nat.two_pow_pos j)
  unfold shift;omega

theorem reset (n j : Nat) : s.clear j (s.row n)=true ↔ 2^j ∣ s.E+n := by
  have e : s.shift j+(s.E+n)=n+2^j*(s.E+1) := by rw [←s.origin];omega
  have w := s.period (s.shift j) (s.E+n) j
  rw [e,s.band] at w
  rw [clear,s.band,←w]
  exact forall_congr' fun i => forall_congr' fun h => forall_congr' fun _ =>
    by rw [s.periodic _ _ _ i h]

theorem active (n j a : Nat) (h : s.E+n=2^j*a) :
    s.read j (s.row n)=decide (a%2=1) := by
  have e : s.shift (j+1)+2^j*a=n+2^(j+1)*(s.E+1) := by rw [←s.origin];omega
  have v := s.stride (s.shift (j+1)) j a
  rw [e,s.periodic _ _ _ _ (s.decrease j)] at v
  rw [read,v]
  exact (show ∀ a b : Bool,((a ^^ b) ^^ a)=b by decide) _ _

theorem raw (j : Nat) (h : j≤s.k) (x : Row) : s.read j x=x (s.q.tap j) := by
  have b : s.q.tap s.k≤s.q.tap j := by
    rcases Nat.eq_or_lt_of_le h with rfl|e
    · exact Int.le_refl _
    exact Int.le_of_lt (s.q.decreasing e)
  rw [read,s.early j h,s.preserved _ _ b,s.origin,Nat.pow_succ,Nat.mul_assoc,
    s.q.active,decide_eq_false (by omega),Bool.xor_false]

theorem tagged (n j m : Nat) (e : s.E+n=2^j*(2*m+1)) :
    s.touch (s.row n) j :=
  ⟨(s.reset _ _).mpr (by rw [e];exact Nat.dvd_mul_right ..),
    by rw [s.active _ _ _ e,decide_eq_true (by omega)]⟩

theorem firstClear {n j : Nat} (a : 2^j ∣ s.E+n) :
    s.q.First (s.row n) (s.clear j) (2^j) := by
  refine ⟨Nat.two_pow_pos _,?_,?_⟩
  · rw [←s.add,s.reset,←Nat.add_assoc]
    exact Nat.dvd_add a (Nat.dvd_refl _)
  intro u hu hi
  rw [←s.add,Bool.eq_false_iff,Ne,s.reset,←Nat.add_assoc]
  intro h
  have := Nat.le_of_dvd hu ((Nat.dvd_add_iff_right a).mpr h)
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Splice
