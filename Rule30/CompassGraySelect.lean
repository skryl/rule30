import Rule30.CompassGrayWords

/-!
The source flips one bit of just one word. The selector scans
the binary rank up to its first zero, toggling that record in
the interleaved Gray code. All other logical bits are retained.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray
open Tally (point indexed quotient due)

def index (n : Nat) := Odometer.first (fun j => !n.testBit j) (n.log2+1)

theorem bits {n k m : Nat} (v : n+1=2^k*(2*m+1)) (j : Nat) :
    (j≤k → n.testBit j=decide (j<k) ∧ (n+1).testBit j=decide (j=k)) ∧
      (k<j → (n+1).testBit j=n.testBit j) := by
  obtain ⟨a,b,c,d⟩ := HeadContact.split v
  constructor
  · intro h
    have p := Nat.testBit_mod_two_pow n (k+1) j
    have q := Nat.testBit_mod_two_pow (n+1) (k+1) j
    rw [a,Nat.testBit_two_pow_sub_one,decide_eq_true (show j<k+1 by omega),Bool.true_and] at p
    rw [b,Nat.testBit_two_pow,decide_eq_true (show j<k+1 by omega),Bool.true_and] at q
    exact ⟨p.symm,q.symm.trans (decide_eq_decide.mpr eq_comm)⟩
  intro h
  rw [show j=j-(k+1)+(k+1) by omega,Nat.testBit_add,Nat.testBit_add,d,c]

theorem selected {n k m : Nat} (v : n+1=2^k*(2*m+1)) : index n=k := by
  have h : k≤n.log2+1 := by
    apply Classical.byContradiction
    intro g
    have t := ((bits v (n.log2+1)).1 (by omega)).1
    rw [Watched.short n _ (by omega),decide_eq_true (by omega)] at t
    contradiction
  apply Tally.found h
  · rw [((bits v k).1 (by omega)).1,decide_eq_false (by omega)];rfl
  intro j hj
  rw [((bits v j).1 (by omega)).1,decide_eq_true hj];rfl

theorem boundary (n : Nat) : ∃ m, n+1=2^(index n)*(2*m+1) := by
  obtain ⟨j,m,v⟩ := Ruler.decompose (n+1) (by omega)
  exact ⟨m,by rw [selected v];exact v⟩

theorem reached (n j : Nat) : 2^j ∣ n+1 ↔ j≤index n := by
  obtain ⟨m,v⟩ := boundary n
  constructor
  · intro h
    by_cases z : j≤index n
    · exact z
    have d := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show index n+1≤j by omega)) h
    rw [v,Nat.pow_succ] at d
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) d)
    omega
  intro h
  rw [v]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right ..)

theorem control (n j : Nat) (h : j≤index n) :
    (!n.testBit j)=decide (j=index n) := by
  obtain ⟨_,v⟩ := boundary n
  rw [((bits v j).1 h).1]
  by_cases z : j=index n
  · simp [z]
  simp [z,show j<index n by omega]

theorem change (n j : Nat) :
    (state (n+1)).record j=((state n).record j ^^ decide (j=index n)) := by
  obtain ⟨_,v⟩ := boundary n
  rw [record,record]
  by_cases z : j=index n
  · rw [((bits v j).1 (by omega)).1,((bits v j).1 (by omega)).2,
      (bits v (j+1)).2 (by omega)]
    simp [z]
  by_cases h : j<index n
  · rw [((bits v j).1 (by omega)).1,((bits v j).1 (by omega)).2,
      ((bits v (j+1)).1 (by omega)).1,((bits v (j+1)).1 (by omega)).2]
    by_cases d : j+1=index n
    · simp [d,h,z]
    simp [h,z,d,show j+1<index n by omega]
  rw [(bits v j).2 (by omega),(bits v (j+1)).2 (by omega)]
  simp [z]

def Words.toggle (u : Words) (j : Nat) : Words :=
  if j%2=0 then ⟨u.x ^^^ 2^(j/2),u.y⟩ else ⟨u.x,u.y ^^^ 2^(j/2)⟩

theorem Words.toggled (u : Words) (j k : Nat) :
    (u.toggle j).record k=(u.record k ^^ decide (k=j)) := by
  unfold toggle record
  by_cases a : j%2=0 <;> by_cases b : k%2=0
  · simp only [a,b,if_true,Nat.testBit_xor,Nat.testBit_two_pow]
    rw [show decide (j/2=k/2)=decide (k=j) from decide_eq_decide.mpr (by omega)]
  · simp [a,b,show k≠j by omega]
  · simp [a,b,show k≠j by omega]
  simp only [if_neg a,if_neg b,Nat.testBit_xor,Nat.testBit_two_pow]
  rw [show decide (j/2=k/2)=decide (k=j) from decide_eq_decide.mpr (by omega)]

def next (u : Words) := u.toggle (index u.rank)

theorem step (n : Nat) : next (state n)=state (n+1) := by
  apply Words.exact
  intro j
  rw [next,rankAt,Words.toggled,change]

theorem advance (u : Words) : (next u).rank=u.rank+1 := by
  have f := step u.rank
  rw [atRank] at f
  rw [f,rankAt]

theorem serial (u : Words) (n : Nat) : iterateSource next u n=state (u.rank+n) := by
  induction n generalizing u with
  | zero => exact (atRank u).symm
  | succ n ih => rw [iterateSource,ih,advance,show u.rank+1+n=u.rank+(n+1) by omega]

theorem retained (u : Words) (j : Nat) :
    (next u).record j=(u.record j ^^ decide (j=index u.rank)) :=
  u.toggled _ _

end Rule30.Rotor.Front.Pair.Compass.Gray
