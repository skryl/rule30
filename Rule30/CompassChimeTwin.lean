import Rule30.CompassChimeSteer

/-!
Two genuine inputs. Only two records of the same word differ.
Both tested records in the first command agree. At the later
command the second operand still agrees but the first differs.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Chime
open Gray (index state)
open Turn (top)

def gap (j : Nat) := 2^(j+3)*3
def twin (j : Nat) := top j+gap j

theorem parallel {n i j : Nat} (h : i=index n) (p : i≤j) :
    i=index (n+gap j) ∧ Turn.branch (n+gap j) i=Turn.branch n i ∧
    Turn.step (n+gap j)=Turn.step n+gap j ∧ duration (n+gap j)=duration n := by
  obtain ⟨r,g⟩ := (show 2^(i+3) ∣ gap j from
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : i+3≤j+3)) (Nat.dvd_mul_right ..))
  obtain ⟨m,v⟩ := Gray.boundary n
  rw [←h] at v
  have u : n+gap j+1=2^i*(2*(m+4*r)+1) := by
    rw [show n+gap j+1=n+1+gap j by omega,v,g,Nat.pow_add,Nat.mul_assoc (2^i),
      ←Nat.mul_add,show 2*m+1+2^3*r=2*(m+4*r)+1 by omega]
  obtain ⟨a,b⟩ := Turn.address u
  rw [show (m+4*r)%4=m%4 by omega,←(Turn.address v).2] at b
  refine ⟨a,b,?_,?_⟩
  · rw [Turn.step,Turn.step,←a,←h,b,Turn.trial,Turn.trial]
    omega
  rw [duration,duration,←a,←h,b]

theorem bits {n j : Nat} (h : n<2^(j+3)) (i : Nat) :
    (n+gap j).testBit i=(n.testBit i ^^ decide (j+3≤i ∧ i≤j+4)) := by
  rw [gap,Nat.add_comm,Nat.testBit_two_pow_mul_add _ h]
  by_cases a : i<j+3
  · simp [a,show ¬j+3≤i by omega]
  have d := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by omega : j+3≤i)))
  rw [if_neg a,d,Bool.false_xor]
  by_cases v : i≤j+4
  · rw [decide_eq_true (by omega)]
    have : i-(j+3)=0 ∨ i-(j+3)=1 := by omega
    rcases this with v|v <;> rw [v] <;> decide
  rw [decide_eq_false (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3<2^2)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem differences {n j : Nat} (h : n<2^(j+3)) (i : Nat) :
    (state (n+gap j)).record i=((state n).record i ^^ decide (i=j+2 ∨ i=j+4)) := by
  rw [Gray.record,Gray.record,bits h,bits h,
    (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) by decide)]
  congr 1
  by_cases a : j+3≤i ∧ i≤j+4 <;> by_cases b : j+3≤i+1 ∧ i+1≤j+4
  · simp [a,b,show i≠j+2 by omega,show i≠j+4 by omega]
  · simp [a,b,show i=j+4 by omega]
  · simp [a,b,show i=j+2 by omega]
  simp [a,b,show i≠j+2 by omega,show i≠j+4 by omega];omega

theorem oneWord {n j : Nat} (h : n<2^(j+3)) :
    (j%2=0 → (state (n+gap j)).y=(state n).y) ∧
    (j%2=1 → (state (n+gap j)).x=(state n).x) := by
  constructor
  · intro p
    apply Nat.eq_of_testBit_eq
    intro i
    rw [←Gray.Words.odd,←Gray.Words.odd,differences h,decide_eq_false (by omega),Bool.xor_false]
  intro p
  apply Nat.eq_of_testBit_eq
  intro i
  rw [←Gray.Words.even,←Gray.Words.even,differences h,decide_eq_false (by omega),Bool.xor_false]

theorem alternate (j : Nat) :
    let k := j+2
    let a := top k
    let b := a+gap j
    k=index b ∧ (state a).record k=false ∧ (state a).record (k+1)=false ∧
      (state b).record k=true ∧ (state b).record (k+1)=false ∧
      Turn.target a=k+1 ∧ Turn.target b=k := by
  let k := j+2
  let a := top k
  let b := a+gap j
  have u : a<2^(j+3) := by
    have := Nat.two_pow_pos j
    unfold a k top
    rw [Nat.pow_add,Nat.pow_add]
    omega
  have s : b+1=2^k*(2*3+1) := by
    have := Nat.two_pow_pos j
    unfold b a k top gap
    rw [Nat.pow_add,Nat.pow_add]
    omega
  obtain ⟨p,t⟩ := Turn.address s
  have v : Turn.branch b k=false := t
  obtain ⟨w,r,_,z⟩ := Turn.crest k
  rw [Turn.inputs w,Bool.and_eq_true] at r
  have e : (state a).record k=false := by simpa [a] using r.1
  have f : (state a).record (k+1)=false := by simpa [a] using r.2
  refine ⟨p,e,f,?_,?_,z,?_⟩
  · change (state (a+gap j)).record k=true
    rw [differences u,decide_eq_true (Or.inl rfl),Bool.xor_true]
    exact r.1
  · change (state (a+gap j)).record (k+1)=false
    rw [differences u,decide_eq_false (by unfold k;omega),Bool.xor_false]
    exact f
  change Turn.target b=k
  rw [Turn.target,←p,v];rfl

end Rule30.Rotor.Front.Pair.Compass.Chime
