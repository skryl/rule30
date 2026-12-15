import Rule30.CompassGrowthCounterSealReplay

/-!
An unordered pair stored in the low bits of a displacement parameter.
The two input orders will share every coordinate and deadline.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin

def valuation (n : Nat) : Nat :=
  if n=0 ∨ n%2=1 then 0 else valuation (n/2)+1
termination_by n
decreasing_by omega

theorem valued (w m : Nat) : valuation (2^w*(2*m+1))=w := by
  induction w with
  | zero => rw [Nat.pow_zero,Nat.one_mul,valuation,if_pos (by omega)]
  | succ w ih =>
    have e : 0<2^w*(2*m+1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,valuation,if_neg (by omega),
      Nat.mul_div_cancel_left _ (by decide : 0<2),ih]

theorem factor (n : Nat) (h : 0<n) : ∃ m,n=2^valuation n*(2*m+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : n%2=1
    · refine ⟨n/2,?_⟩
      rw [valuation,if_pos (Or.inr a),Nat.pow_zero,Nat.one_mul]
      omega
    obtain ⟨m,g⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨m,?_⟩
    rw [valuation,if_neg (by omega),Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,←g]
    omega

def decode (k : Nat) : Nat × Nat :=
  let w := valuation k
  (w-1,k/2^w/2%2^w)

variable (x y : Nat)

def digits := max x y+1
def unit := 2^digits x y
def label := unit x y*(2*min x y+1)
def base := 2^(2*digits x y+1)
def slack (q : Nat) := (q-label x y)%base x y

theorem capacity : max x y<unit x y ∧ label x y<base x y := by
  have g : digits x y<unit x y := Nat.lt_two_pow_self
  have h : max x y<unit x y := by unfold digits at g;omega
  refine ⟨h,?_⟩
  rw [base,Nat.two_mul,Nat.add_assoc,Nat.pow_add,Nat.pow_succ]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  unfold unit at h
  omega

theorem symmetric (q : Nat) : slack x y q=slack y x q := by
  simp only [slack,label,base,unit,digits,Nat.max_comm x y,Nat.min_comm x y]

theorem recover {q : Nat} (g : base x y≤q) :
    decode (q-slack x y q)=(max x y,min x y) := by
  let v := unit x y
  let u := (q-label x y)/base x y
  let m := min x y
  have p : 0<v := Nat.two_pow_pos _
  have a : label x y<q := Nat.lt_of_lt_of_le (capacity x y).2 g
  have e : q-slack x y q=label x y+base x y*u := by
    have f := Nat.mod_add_div (q-label x y) (base x y)
    unfold slack u
    omega
  have r : base x y=v*(2*v) := by
    rw [base,Nat.two_mul,Nat.add_assoc,Nat.pow_add,Nat.pow_succ,Nat.mul_comm _ 2];rfl
  have s : q-slack x y q=2^digits x y*(2*(m+v*u)+1) := by
    rw [e,r,Nat.mul_assoc v (2*v) u,Nat.mul_assoc 2 v u]
    change v*(2*m+1)+v*(2*(v*u))=v*(2*(m+v*u)+1)
    rw [←Nat.mul_add,Nat.mul_add 2]
    congr 1
    omega
  have l : m<v := Nat.lt_of_le_of_lt (show m≤max x y by unfold m;omega) (capacity x y).1
  rw [decode,s,valued,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    show (2*(m+v*u)+1)/2=m+v*u by omega]
  change (max x y+1-1,(m+v*u)%v)=_
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Twin
