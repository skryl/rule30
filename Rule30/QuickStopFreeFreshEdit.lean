import Rule30.QuickStopFreeFresh

/-! A single site 26 intervention cannot alter the immediate
decision after three ordinary misses. It can change a later trial. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

def toggle (x : Row) : Row := fun i => if i=26 then !x i else x i

variable {x : Row} {n z k : Nat}

theorem only26 (x : Row) (i : Int) : toggle x i≠x i ↔ i=26 := by
  by_cases h : i=26 <;> simp [toggle,h]

theorem primed (a : Primed x) : Primed (toggle x) := by
  constructor
  · intro i
    rw [toggle,if_neg (by omega),a.1]
  rw [←a.2]
  apply Twenty.equal_mod
  intro i l
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,toggle,if_neg (by omega)]

theorem upper (g : Upper x n z) : Upper (toggle x) n (z ^^^ 2^25) := by
  intro i l
  rw [toggle,g i l,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=25
  · subst i
    rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem inversion (x : Row) : operand (toggle x)=operand x ^^^ 2^5 := by
  apply equal_bits (operand_lt _) (Nat.xor_lt_two_pow (operand_lt x) (by decide))
  intro i h
  rw [bit _ h,toggle,Nat.testBit_xor,Nat.testBit_two_pow,bit _ h]
  by_cases u : i=5
  · subst i
    rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

private theorem fixed : ∀ z : Fin 128, Map.Wave.cold z.val=true ∨ z.val=39 ∨ z.val=125 →
    choose (z.val ^^^ 2^5)=choose z.val := by decide +kernel

theorem immediate (a : Primed x) (l : 3≤k) (p : ∀ i<k,issued x i=false) :
    delay (toggle (run x (11*k)))=choice x k := by
  rw [choice,delay,delay,inversion]
  apply fixed ⟨_,operand_lt _⟩
  rcases Map.Wave.classify a p l with u|u
  · exact Or.inl u.1
  exact Or.inr u.1

def Silent (x : Row) := (∀ r,run x r 3=idle r) ∧ ∀ i,issued x i=false

def Trigger (x : Row) (k : Nat) :=
  First (issued x) k ∧
  (∀ r<11*k+32,run x r 3=idle r) ∧
  (∀ r,reports x r ↔ r=11*k+32) ∧
  ∀ r,11*k+32≤r → ∃ j,j<34 ∧ run x (r+j) 3≠run x (r+j+11) 3

theorem trigger (a : Primed x) (v : Upper x (27+11*k) z) (e : clear z k=true)
    (h : sample (raw z k)=125) : Trigger x k := by
  have w := a.positive v (by decide) e (by rw [h];decide)
  have g := a.break_at w
  rw [arrival,choice,delay,a.prefix v (by decide) e (Nat.le_refl _),h,show choose 125=2 by decide,
    show 11*(k+2)+10=11*k+32 by omega] at g
  exact ⟨w,g⟩

theorem silence (a : Primed x) (v : Upper x (35+11*k) z) (e : clear z k=true)
    {i : Fin (state false).size} (h : raw z k%2^35=(state false).get i.val) :
    Silent x := by
  obtain ⟨g,u,p⟩ := a.path v (by decide) e
  have s := (g.neutral (i:=i) u h).running.2
  have q (j : Nat) : issued x j=false := by
    by_cases l : j<k
    · exact p j l
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [issued,choice,Nat.mul_add,run_add]
    exact s m
  exact ⟨(waiting a q 0).1,q⟩

end Rule30.Quick.Stop.Free.Port.Fresh
