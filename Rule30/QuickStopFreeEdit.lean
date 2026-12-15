import Rule30.QuickStopFreeNeutral

/-! Invert a single site at a trial boundary, then use ordinary
Rule 30 again. On the neutral orbit the same site is effective
at every trial. The seven-bit operand sets the delay. -/
namespace Rule30.Quick.Stop.Free.Port

def invert (x : Row) : Row := fun i => if i=22 then !x i else x i

def changed (x : Row) (k : Nat) := invert (run x (11*k))

def edit (x : Row) (k t : Nat) :=
  if t<11*k then run x t else run (changed x k) (t-11*k)

variable {x : Row} {k t n z : Nat}

theorem one (x : Row) (k : Nat) (i : Int) :
    edit x k (11*k) i≠run x (11*k) i ↔ i=22 := by
  rw [edit,if_neg (Nat.lt_irrefl _),Nat.sub_self,run,changed,invert]
  by_cases e : i=22 <;> simp [e]

theorem Upper.invert (h : Upper x n z) :
    Upper (Port.invert x) n (z ^^^ 2^21) := by
  intro i l
  rw [Port.invert,h i l,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : i=21
  · subst i
    rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem Primed.invert (a : Primed x) : Primed (Port.invert x) := by
  constructor
  · intro i
    rw [Port.invert,if_neg (by omega),a.1]
  rw [←a.2]
  apply Twenty.equal_mod
  intro i l
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,Port.invert,if_neg (by omega)]

theorem flipped (x : Row) : operand (invert x)=operand x ^^^ 2 := by
  obtain ⟨z,h,_⟩ := Upper.witness x 27
  rw [h.read (by decide),h.invert.read (by decide)]
  unfold sample
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 128=2^7 by decide,Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_xor,Nat.testBit_two_pow,
    show (2:Nat)=2^1 by decide,Nat.testBit_two_pow]
  by_cases l : i<7
  · rw [decide_eq_true l,Bool.true_and,Bool.true_and]
    by_cases g : i=1
    · subst i;rfl
    rw [decide_eq_false (by omega),decide_eq_false (by omega)]
  rw [decide_eq_false l,Bool.false_and,Bool.false_and,decide_eq_false (by omega)]
  rfl

def lag (x : Row) := if operand x=42 then 43 else 32

theorem Neutral.force (a : Neutral x) :
    First (issued (invert x)) 0 ∧ arrival (invert x) 0=lag x := by
  have h : choice (invert x) 0=choose (operand x ^^^ 2) := by
    change choose (operand (invert x))=_
    rw [flipped]
  constructor
  · refine ⟨?_,fun j u => by omega⟩
    rw [issued,h]
    rcases a.toggle.1 with v|v <;> rw [v] <;> decide
  rw [arrival,lag,h]
  rcases a.toggle.1 with v|v <;> rw [v] <;> decide

theorem Neutral.effect (a : Neutral x) (k : Nat) :
    let y := changed x k
    let d := lag (run x (11*k))
    (∀ s<d,run y s 3=idle s) ∧
    (∀ s,reports y s ↔ s=d) ∧
    (∀ s,d≤s → ∃ j,j<34 ∧ run y (s+j) 3≠run y (s+j+11) 3) := by
  have h := a.returned k
  have v := h.primed.invert.break_at h.force.1
  rw [h.force.2] at v
  exact v

theorem Neutral.history (a : Neutral x) (k : Nat) :
    let T := 11*k+lag (run x (11*k))
    (∀ t<T,edit x k t 3=run x t 3) ∧
    (edit x k T 3=true ∧ run x T 3=false) ∧
    ∀ t,T≤t → ∃ j,j<34 ∧ edit x k (t+j) 3≠edit x k (t+j+11) 3 := by
  have v := a.effect k
  dsimp only at v ⊢
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro t l
    rw [edit]
    split
    · rfl
    rw [v.1 _ (by omega),a.running.1,idle,idle,show (t-11*k)%11=t%11 by omega]
  · rw [edit,if_neg (by omega),Nat.add_sub_cancel_left]
    exact ((v.2.1 _).mpr rfl).2.2.2.2.2
  · rw [a.running.1,idle,lag]
    split
    · rw [show (11*k+43)%11=10 by omega];decide
    rw [show (11*k+32)%11=10 by omega];decide
  intro t l
  obtain ⟨j,b,c⟩ := v.2.2 (t-11*k) (by omega)
  refine ⟨j,b,?_⟩
  rw [edit,edit,if_neg (by omega),if_neg (by omega),
    show t+j-11*k=t-11*k+j by omega,show t+j+11-11*k=t-11*k+j+11 by omega]
  exact c

theorem neutral_lag (k : Nat) :
    lag (run (seedRow seed) (11*k))=if k%2=0 then 43 else 32 := by
  rw [lag,alternating]
  split <;> decide

end Rule30.Quick.Stop.Free.Port
