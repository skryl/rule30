import Rule30.CompassQueueFast

/-! Tests on finite moving bands. A candidate age is accepted to
precision j exactly when its low j binary digits agree. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
variable (c : Clock)

def matchesAt (x y : Row) (j : Nat) :=
  (List.range (c.distance j)).all fun i => x (c.d-↑i)==y (c.d-↑i)

theorem band (x y : Row) (j : Nat) :
    c.matchesAt x y j=true ↔ ∀ i>c.tap j, i≤c.d → x i=y i := by
  rw [matchesAt,List.all_eq_true]
  simp only [List.mem_range,beq_iff_eq,tap]
  constructor
  · intro h i a b
    have v := h (c.d-i).toNat (by omega)
    rwa [show c.d-↑(c.d-i).toNat=i by omega] at v
  intro h i hi
  exact h _ (by omega) (by omega)

theorem stride (n j k : Nat) :
    c.row (n+2^j*k) (c.tap j)=(c.row n (c.tap j) ^^ decide (k%2=1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Bool.eq_not_of_ne (c.front _ j).1,ih]
    by_cases a : k%2=1
    · simp [a,show (k+1)%2≠1 by omega]
    simp [a,show (k+1)%2=1 by omega]

theorem periodic (n j k : Nat) :
    ∀ i>c.tap j, c.row (n+2^j*k) i=c.row n i := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i p
    rw [Nat.mul_succ,←Nat.add_assoc,(c.front _ j).2 i p,ih i p]

theorem period (n d j : Nat) :
    c.matchesAt (c.row (n+d)) (c.row n) j=true ↔ 2^j ∣ d := by
  rw [c.band]
  constructor
  · intro h
    by_cases z : d=0
    · rw [z];exact Nat.dvd_zero _
    let i := Gray.index (d-1)
    obtain ⟨m,e⟩ := Gray.boundary (d-1)
    have v : 2^i*(2*m+1)=d := by rw [←e,Nat.sub_add_cancel (by omega)]
    by_cases p : i<j
    · have u := h _ (c.decreasing p) (by unfold tap;omega)
      rw [←v,c.stride,decide_eq_true (by omega),Bool.xor_true] at u
      simp at u
    rw [←v]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
  rintro ⟨k,rfl⟩ i hi _
  exact c.periodic _ _ k i hi

theorem residue (n m j : Nat) :
    c.matchesAt (c.row n) (c.row m) j=true ↔ n%2^j=m%2^j := by
  have h (a b : Nat) (p : b≤a) :
      c.matchesAt (c.row a) (c.row b) j=true ↔ a%2^j=b%2^j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [c.period]
    constructor
    · rintro ⟨k,rfl⟩
      exact Nat.add_mul_mod_self_left ..
    intro e
    have u := Nat.mod_add_div (b+d) (2^j)
    have v := Nat.mod_add_div b (2^j)
    rw [e] at u
    refine ⟨(b+d)/2^j-b/2^j,?_⟩
    rw [Nat.mul_sub]
    omega
  rcases Nat.le_total m n with p|p
  · exact h _ _ p
  rw [eq_comm (a:=n%2^j),←h _ _ p,c.band,c.band]
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ => eq_comm

/-- A future reference at the requested low digits can always be
computed from the installed row and its initial age. -/
def offset (a j : Nat) := a+2^j*(c.E+1)-c.E
def check (x : Row) (a j : Nat) := c.matchesAt x (c.row (c.offset a j)) j

theorem offset_age (a j : Nat) : c.E+c.offset a j=a+2^j*(c.E+1) := by
  have h := Nat.le_mul_of_pos_left (c.E+1) (Nat.two_pow_pos j)
  unfold offset
  omega

theorem test (n a j : Nat) :
    c.check (c.row n) a j=true ↔ (c.E+n)%2^j=a%2^j := by
  rw [check,c.residue]
  have z : (c.E+c.offset a j)%2^j=a%2^j := by
    rw [c.offset_age,Nat.add_mul_mod_self_left]
  rw [←z]
  constructor
  · intro e
    rw [←Nat.add_mod_mod,←Nat.add_mod_mod c.E (c.offset a j),e]
  intro e
  have u := Nat.mod_add_div (c.E+n) (2^j)
  have v := Nat.mod_add_div (c.E+c.offset a j) (2^j)
  have w : n+2^j*((c.E+c.offset a j)/2^j)=c.offset a j+2^j*((c.E+n)/2^j) := by omega
  rw [←Nat.add_mul_mod_self_left n (2^j) ((c.E+c.offset a j)/2^j),w,Nat.add_mul_mod_self_left]

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock
