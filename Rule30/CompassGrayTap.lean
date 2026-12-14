import Rule30.CompassGraySelect

/-!
At each visited record j the selector and data have physical
representatives. The data is on the following tap. A single
constant polarity correction is needed for each address on its
selected visits. On passing visits the data is literal.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Gray
open Tally (Board point indexed quotient due)
open Ruler (frame)

abbrev Panel := Board

theorem entry {n j : Nat} (v : j≤index n) : ∃ c, n=point j c := by
  obtain ⟨m,e⟩ := (reached n j).mpr v
  have h : 0<m := by
    by_cases z : m=0
    · simp [z] at e
    omega
  refine ⟨m-1,?_⟩
  rw [point,Nat.sub_add_cancel h,←e,Nat.add_sub_cancel]

theorem visits (j c : Nat) : j≤index (point j c) := (reached ..).mp (due j c)

theorem even (j m : Nat) :
    point j (2*m)=point j 0+2^(j+1)*m := by
  have u := indexed j (2*m)
  have v := indexed j 0
  rw [Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,Nat.succ_eq_add_one] at u
  rw [Nat.mul_one] at v
  omega

theorem odd (j m : Nat) : point j (2*m+1)=point (j+1) m := by
  rw [point,point,Nat.pow_succ,Nat.mul_assoc (2^j),Nat.mul_succ 2 m,
    show 2*m+1+1=2*m+2 by omega]

theorem status (j c : Nat) :
    (point j c).testBit j=decide (c%2=1) ∧
    (point j c).testBit (j+1)=decide (c/2%2=1) := by
  have e (n k : Nat) : n.testBit k=decide (n/2^k%2=1) := by
    rw [←Nat.testBit_zero,←Nat.testBit_add,Nat.zero_add]
  rw [e,e,Nat.pow_succ,←Nat.div_div_eq_div_mul,quotient]
  exact ⟨rfl,rfl⟩

def switch (n j : Nat) := decide (j=index n)

theorem choice (j c : Nat) : switch (point j c) j=decide (c%2=0) := by
  rw [switch,←control _ _ (visits ..),(status j c).1]
  by_cases e : c%2=0
  · simp [e]
  simp [e,show c%2=1 by omega]

theorem position (j c : Nat) :
    (state (point j c)).record j=(decide (c%2=1) ^^ decide (c/2%2=1)) := by
  rw [record,(status j c).1,(status j c).2]

namespace Panel
variable (q : Panel)

def rowAt (n : Nat) := q.row q.cap n
def receiver (j : Nat) := q.tap (j+1)
def bias (j : Nat) := q.rowAt (point j 0) (q.receiver j)

theorem address {n j : Nat} (v : j≤index n) :
    q.rowAt n (q.tap j)=switch n j := by
  obtain ⟨c,rfl⟩ := entry v
  rw [rowAt,(q.carry (Nat.le_refl _) (indexed j c)).2,choice]
  exact decide_eq_decide.mpr (by omega)

theorem separated (j m n : Nat) :
    let x := q.rowAt (n+2^j*m)
    let y := q.rowAt n
    (∀ i>q.tap j, x i=y i) ∧ x (q.tap j)=(y (q.tap j) ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have f := q.separate q.cap (n+2^j*m) j 0
    rw [Ruler.origin,Ruler.origin] at f
    have p := Bool.eq_not_of_ne f.1
    simp only [rowAt,Nat.mul_succ,← Nat.add_assoc] at ih ⊢
    refine ⟨fun i hi => (f.2 i hi).trans (ih.1 i hi),?_⟩
    rw [p,ih.2]
    by_cases e : m%2=0
    · simp [e,show (m+1)%2=1 by omega]
    simp [show m%2=1 by omega,show (m+1)%2≠1 by omega]

theorem same {n j : Nat} (s : j=index n) :
    ∀ i>q.receiver j, q.rowAt n i=q.rowAt (point j 0) i := by
  obtain ⟨m,h⟩ := boundary n
  rw [←s] at h
  have e : n=point j (2*m) := by rw [point,←h,Nat.add_sub_cancel]
  rw [e,even]
  exact (q.separated (j+1) m _).1

theorem data {n j : Nat} (v : j≤index n) :
    q.rowAt n (q.receiver j)=
      ((state n).record j ^^ (q.bias j && switch n j)) := by
  obtain ⟨c,rfl⟩ := entry v
  rw [position,choice]
  by_cases u : c%2=0
  · have h := (q.separated (j+1) (c/2) (point j 0)).2
    rw [←even,show 2*(c/2)=c by omega] at h
    rw [receiver,h,bias,receiver]
    simp [u,Bool.xor_comm]
  have eq : point j c=point (j+1) (c/2) := by rw [←odd,show 2*(c/2)+1=c by omega]
  rw [eq,rowAt,receiver,(q.carry (Nat.le_refl _) (indexed (j+1) (c/2))).2]
  simp [u,show c%2=1 by omega]
  by_cases h : c/2%2=0
  · simp [h];omega
  simp [show c/2%2=1 by omega];omega

end Panel
end Rule30.Rotor.Front.Pair.Compass.Gray
