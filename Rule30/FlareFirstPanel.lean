import Rule30.FlareFirstExamples

/-! Finite installations for the sensitivity witnesses. Both inputs have
the same arbitrary tail after site a+43. They differ only at site a+1. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
open Center (word_bit)
open Center.Reverse (word short)

def panel (a : Int) (w : Nat) (tail : Row) : Row := fun i =>
  if i<a then bit (38+i) else if i<a+44 then w.testBit (i-a).toNat else tail i

def Adjacent (x y : Row) (a : Int) :=
  x (a+1)≠y (a+1) ∧ ∀ i, i≠a+1 → x i=y i

variable {a : Int} {w : Nat} {tail : Row}

theorem panelWord (h : w<64) (tail : Row) (a : Int) :
    word (panel a w tail) a 44=w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : i<44
  · rw [word_bit _ _ u]
    simp only [panel,if_neg (show ¬a+(i:Int)<a by omega),
      if_pos (show a+(i:Int)<a+44 by omega),show (a+↑i-a).toNat=i by omega]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 44≤i)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) l),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : w<2^44) l)]

theorem panelStart (u : w.testBit 0 ≠ bit (38+a)) (tail : Row) :
    Changed (panel a w tail) a (38+a) := by
  constructor
  · intro i l
    rw [panel,if_pos l,show 38+a+(i-a)=38+i by omega]
  simpa [panel,show a<a+44 by omega] using u

theorem adjacent (a : Int) (w : Nat) (tail : Row) :
    Adjacent (panel a w tail) (panel a (w ^^^ 2) tail) a := by
  have c : ∀ i : Nat, (2:Nat).testBit i = decide (1=i) := by
    intro i
    rw [show (2:Nat)=2^1 by rfl,Nat.testBit_two_pow]
  constructor
  · simp [panel,show ¬a+1<a by omega,show (a+1-a).toNat=1 by omega,Nat.testBit_xor,c]
  intro i g
  unfold panel
  split
  · rfl
  split
  · rw [Nat.testBit_xor,c,decide_eq_false (by omega),Bool.xor_false]
  rfl

def slot (a : Int) : Fin 143 := ⟨((38+a)%143).toNat,by omega⟩

theorem alignment (a : Int) : Aligned a (slot a).val := by
  unfold Aligned slot
  dsimp
  omega

theorem start {x : Row} (h : Changed x a (38+a)) :
    Changed x a (slot a).val := by
  have e : (38+a)%143=(↑(slot a).val:Int)%143 := by unfold slot;dsimp;omega
  exact ⟨h.1.phase e,by rw [←same e];exact h.2⟩

/-- Changing the very next site can defer a report by at least eleven
ticks. There is no promise that the second installation eventually fires. -/
theorem sensitive (l : 56≤a) (h : paths (slot a).val=none) (tail : Row) :
    ∃ w : Nat, w<64 ∧
      let x := panel a w tail
      let y := panel a (w ^^^ 2) tail
      Changed x a (38+a) ∧ Changed y a (38+a) ∧ Adjacent x y a ∧
      ∃ t, Timed x y t := by
  obtain ⟨v,r,n,m⟩ := counter h
  have e := m
  simp only [switching,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨lt,b,_⟩ := e.1.1
  have e' : bit (38+a) = bit (slot a).val := same (by unfold slot;dsimp;omega)
  rw [←e'] at b
  have b' : (v ^^^ 2).testBit 0≠bit (38+a) := by
    rw [Nat.testBit_xor,show (2:Nat).testBit 0=false by rfl,Bool.xor_false]
    exact b
  have c : v ^^^ 2 <64 :=
    (show ∀ i : Fin 64,i.val ^^^ 2<64 by decide +kernel) ⟨v,lt⟩
  have u := panelStart b tail
  have z := panelStart b' tail
  exact ⟨v,lt,u,z,adjacent ..,_,discriminate (start u).1 (start z).1 (alignment a) l
    (panelWord lt tail a) (panelWord c tail a) m⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
