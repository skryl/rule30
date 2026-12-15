import Rule30.QuickStopLoopbackInput

/-! Single-cell changes at the second symbol, head or rule pin. -/
namespace Rule30.Quick.Stop.Free.Port.Loopback

def switch (x : Row) : Row := fun i => if i=23 then !x i else x i
def slot (x : Row) : Row := fun i => if i=24 then !x i else x i

variable {x : Row}

theorem tailChange (x : Row) (i : Int) : switch x i≠x i ↔ i=23 := by
  unfold switch
  by_cases h : i=23 <;> simp [h]

theorem headChange (x : Row) (i : Int) : invert x i≠x i ↔ i=22 := by
  unfold invert
  by_cases h : i=22 <;> simp [h]

theorem ruleChange (x : Row) (i : Int) : slot x i≠x i ↔ i=24 := by
  unfold slot
  by_cases h : i=24 <;> simp [h]

theorem Write.remove (p : Write x) : Last (invert x) false := by
  apply last_of_operand p.1.primed.invert (flipped x)
  rw [p.2]
  decide

theorem Write.noRule (p : Write x) : Last (slot x) true := by
  have v := p.1.primed
  have a : Primed (slot x) := by
    constructor
    · intro i
      rw [slot,if_neg (by omega),v.1]
    rw [←v.2]
    apply Twenty.equal_mod
    intro i l
    rw [low_bit _ (by omega),low_bit _ (by omega),move,move,slot,if_neg (by omega)]
  have e : operand (slot x)=71 := by
    calc
      _ = operand (slot x)%2^7 := by
        unfold operand
        omega
      _ = 71%2^7 := by
        apply Twenty.equal_mod
        intro i l
        rw [Port.bit _ l,slot,←Port.bit x l,p.2]
        have h : ∀ i : Fin 7,
            (if (21:Int)+↑i.val=24 then !(79:Nat).testBit i.val else (79:Nat).testBit i.val)
              =(71:Nat).testBit i.val := by decide +kernel
        exact h ⟨_,l⟩
      _ = 71 := rfl
  exact last_of_operand a e (by decide)

theorem Both.different (a : Both x) :
    Primed (switch x) ∧ operand (switch x)=46 := by
  have p := a.1.primed
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [switch,if_neg (by omega),p.1]
  · rw [←p.2]
    apply Twenty.equal_mod
    intro i l
    rw [low_bit _ (by omega),low_bit _ (by omega),move,move,switch,if_neg (by omega)]
  calc
    _ = operand (switch x)%2^7 := by unfold operand;omega
    _ = 46%2^7 := by
      apply Twenty.equal_mod
      intro i l
      rw [Port.bit _ l,switch,←Port.bit x l,a.2]
      have h : ∀ i : Fin 7,
          (if (21:Int)+↑i.val=23 then !(42:Nat).testBit i.val else (42:Nat).testBit i.val)
            =(46:Nat).testBit i.val := by decide +kernel
      exact h ⟨_,l⟩
    _ = 46 := rfl

theorem Both.fewer (a : Both x) : tape (switch x)=[true,false] ∧ append (switch x)=false := by
  obtain ⟨u,w,z,s⟩ := bits (switch x)
  obtain ⟨p,e⟩ := a.different
  rw [tape,append,present p,u,w,z,s,e]
  decide

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

private theorem testSwitch : ∀ j : Fin (state false).size, ∀ i : Fin 8,
    let p := (state false).get j.val + 34359738368*i.val
    sample p=42 → sample (advance (p ^^^ 2^22))=125 := by
  decide +kernel

theorem Both.transfer (a : Both x) : operand (run (switch x) 11)=125 := by
  obtain ⟨z,v,l⟩ := Upper.witness x 38
  obtain ⟨j,m⟩ := a.1.2
  change low x%2^35=(state false).get j.val at m
  rw [v.equal (by decide) (by decide)] at m
  have b : z/34359738368<8 := by omega
  have g := testSwitch j ⟨_,b⟩
  dsimp only at g
  rw [←m,show z%2^35+34359738368*(z/34359738368)=z by omega] at g
  have d : Upper (switch x) 38 (z ^^^ 2^22) := by
    intro i h
    rw [switch,v i h,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : i=22
    · subst i
      rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  rw [(a.different.1.replay (n:=27) d).read (by decide)]
  exact g ((v.read (by decide)).symm.trans a.2)

theorem Both.delete (a : Both x) : Last (run (switch x) 11) false := by
  obtain ⟨p,e⟩ := a.different
  exact last_of_operand (p.reset (by rw [delay,e];decide)) a.transfer (by decide)

end Rule30.Quick.Stop.Free.Port.Loopback
