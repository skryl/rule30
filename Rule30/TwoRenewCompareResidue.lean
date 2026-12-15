import Rule30.TwoRenewCompareScan

/-!
Test the Y phase only on the X expiry subsequence. One input
array reads X alone. The other reads Y alone. The number of
comparisons is q, even when either input starts above its reload.
-/
namespace Rule30.Two.Renewal.Compare

def visit (a x i : Nat) := x+(a+1)*i
def xs (a b x : Nat) : Values := fun i => visit a x i%(b+1)
def ys (b y : Nat) : Values := fun _ => y%(b+1)

def Match (a b x y i : Nat) := equal (xs a b x i) (ys b y i) (width b)=true

theorem difference_mod (t y q : Nat) (h : y≤t) :
    q ∣ t-y ↔ t%q=y%q := by
  constructor
  · rintro ⟨d,e⟩
    rw [show t=y+q*d by omega,Nat.add_mul_mod_self_left]
  intro e
  have s := Nat.mod_add_div t q
  have u := Nat.mod_add_div y q
  rw [show t-y=q*(t/q)-q*(y/q) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem hit_x (a x i : Nat) : due a x (visit a x i)=true := by
  rw [marks,visit]
  exact ⟨by omega,i,by omega⟩

theorem listed {a x t : Nat} (h : due a x t=true) : ∃ i, t=visit a x i := by
  rw [marks] at h
  obtain ⟨l,i,e⟩ := h
  exact ⟨i,by unfold visit;omega⟩

theorem ordered (a x i j : Nat) : visit a x i<visit a x j ↔ i<j := by
  unfold visit
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge
      (Nat.add_le_add_left (Nat.mul_le_mul_left (a+1) e) x) h)
  exact fun h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos _)) _

theorem exact_match (a b x y i : Nat) :
    Match a b x y i ↔ visit a x i%(b+1)=y%(b+1) := by
  have h (j : Nat) : j%(b+1)<2^width b := by
    have l : j%(b+1)<b+1 := Nat.mod_lt j (by omega)
    have := fits b
    omega
  exact exact_eq (h _) (h _)

theorem periodic (a b x y i : Nat) :
    Match a b x y (i%(b+1)) ↔ Match a b x y i := by
  rw [exact_match,exact_match,visit,visit,Nat.add_mod x,
    Nat.mul_mod_mod,←Nat.add_mod]

theorem covered (a b x y : Nat) :
    Halts (step Source.table) (stopped Source.table) (Source.start a b x y) ↔
    ∃ i, i<b+1 ∧ Match a b x y i := by
  rw [Source.halts]
  constructor
  · rintro ⟨t,⟨u,v⟩,_⟩
    obtain ⟨i,rfl⟩ := listed u
    rw [marks] at v
    exact ⟨i%(b+1),Nat.mod_lt _ (Nat.succ_pos _),
      (periodic _ _ _ _ _).mpr ((exact_match _ _ _ _ _).mpr
        ((difference_mod _ _ _ v.1).mp v.2))⟩
  rintro ⟨i,_,h⟩
  let j := i+(b+1)*y
  have c : visit a x j=visit a x i+(b+1)*((a+1)*y) := by
    rw [visit,visit,show j=i+(b+1)*y by rfl,Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm]
  have z : y≤visit a x j := by
    rw [c,Nat.succ_mul,Nat.succ_mul];omega
  have e : Joint (due a x) (due b y) (visit a x j) := by
    refine ⟨hit_x _ _ _,?_⟩
    rw [marks,difference_mod _ _ _ z,and_iff_right z,c,Nat.add_mul_mod_self_left]
    exact (exact_match _ _ _ _ _).mp h
  obtain ⟨t,_,p⟩ := earliest e
  exact ⟨t,p⟩

theorem match_iff (a b x y i : Nat) (hy : y≤b) :
    Match a b x y i ↔ Joint (due a x) (due b y) (visit a x i) := by
  rw [exact_match,Joint,and_iff_right (hit_x _ _ _),marks,Nat.mod_eq_of_lt (show y<b+1 by omega)]
  constructor
  · intro e
    have z := Nat.mod_le (visit a x i) (b+1)
    rw [e] at z
    exact ⟨z,(difference_mod _ _ _ z).mpr (by rw [e,Nat.mod_eq_of_lt (by omega)])⟩
  rintro ⟨l,d⟩
  rw [(difference_mod _ _ _ l).mp d,Nat.mod_eq_of_lt (by omega)]

end Rule30.Two.Renewal.Compare
