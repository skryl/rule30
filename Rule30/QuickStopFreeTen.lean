import Rule30.QuickStopFreeTenTable

/-! One fixed intervention at the boundary. Inverting
site 10 preserves the six-cell entrance. At the third
small test the word is 2 instead of a hit, or 18
instead of a miss. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Ten

def change (x : Row) : Row := fun j => if j=10 then !x j else x j
def quick (x : Row) := decide (delay x=2)

variable {x : Row} {t k : Nat}

theorem active (a : Primed x) : Armed (change x) := by
  constructor
  · intro i
    rw [change,if_neg (by omega),a.1]
  rw [←a.armed.2]
  apply Twenty.equal_mod (n:=6)
  intro i h
  rw [low_bit _ (by omega),low_bit _ (by omega),change,if_neg (by omega)]

theorem loaded (a : Primed x) : (layer (quick x) 0).has (change x) := by
  let i := digit x%64
  have l : i<64 := Nat.mod_lt _ (by decide)
  have v : Upper x 26 (key i) := by
    apply trim (readProfile a).2 (by decide)
    unfold i key;omega
  have u : Upper (change x) 26 (key i ^^^ 2^9) := by
    intro j h
    rw [change,v j h,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : j=9
    · subst j
      rw [if_pos (by decide),decide_eq_true rfl,Bool.xor_true]
    rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]
  have e : delay x=choose i := by
    rw [tap v (by decide),sample,Nat.shiftRight_eq_div_pow,key,
      Nat.add_mul_div_left _ _ (by decide),show 0xa5a8e/2^20=0 by decide,Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨g,w,y⟩ := enter ⟨_,l⟩
  dsimp only at g w y
  rw [quick,e]
  refine ⟨⟨_,g⟩,?_⟩
  dsimp only
  rw [w,y];exact u

private theorem column : ∀ t : Fin 11, ∀ j : Fin (Free.layer false t.val).size,
    1≤(Free.layer false t.val).width ∧
      ((Free.layer false t.val).get j.val).testBit 0=(0x7c3:Nat).testBit t.val := by
  decide +kernel

theorem clock (a : Armed x) (w : hit x=false) (l : t<11) :
    run x t 0=(0x7c3:Nat).testBit t := by
  have v := round a (t:=t) (by rw [w];exact Nat.le_of_lt l)
  rw [w] at v
  obtain ⟨j,m⟩ := v.2
  obtain ⟨d,h⟩ := column ⟨t,l⟩ j
  change 1≤(Free.layer false t).width at d
  rw [←m,←Agree.truncate _ _ 0 d,low_bit _ (by decide)] at h
  exact h

theorem gate {z n : Nat} (u : Upper x n z) (l : 11≤n) :
    Free.word x=(z/64)%32 := by
  apply Twenty.equal_mod (n:=5)
  intro i h
  rw [Nat.testBit_shiftRight,low_bit _ (by omega),move,show 64=2^6 by decide,←Nat.testBit_add,
    show (1:Int)+↑(7+i:Nat)-1=1+↑(i+6:Nat) by omega,u _ (by omega)]

theorem sample (a : Primed x) (v : k≤2) (p : ∀ j<k,trial (change x) j=false) :
    Free.word (run (change x) (11*k))=
      (if k=0 then 2 else if k=1 then 20 else if quick x then 2 else 18) := by
  have d (t : Nat) (l : t<11*k) :
      run (change x) t 0=(0x7c3:Nat).testBit (t%11) := by
    have f := (active a).visit (k:=t/11) (fun j e => p j (by omega))
    have h := clock f (p _ (by omega)) (t:=t%11) (by omega)
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at h
    exact h
  obtain ⟨i,u⟩ := follow (route (quick x)) (loaded a) (by omega) d
  obtain ⟨g,r⟩ := read (quick x) ⟨k,by omega⟩ i
  exact (gate u g).trans r

theorem trials (a : Primed x) :
    (∀ j<2,trial (change x) j=false) ∧ trial (change x) 2=(!quick x) := by
  have v : trial (change x) 0=false := by
    rw [trial,hit,sample a (by decide) (by intro j e;omega)];cases quick x <;> decide
  have w : trial (change x) 1=false := by
    rw [trial,hit,sample a (by decide) (fun j l => by rw [show j=0 by omega];exact v)];cases quick x <;> decide
  have r (j : Nat) (l : j<2) : trial (change x) j=false := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact v
    exact w
  refine ⟨r,?_⟩
  rw [trial,hit,sample a (by decide) r]
  cases quick x <;> decide

end Rule30.Quick.Stop.Free.Port.Map.Ten
