import Rule30.CompassQueueFlarePortMask

/-! Only the low eight bits are installed. In particular, there is
no constraint at the ninth bit or further along the input row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
open Center (word_bit)
open Center.Reverse (word short crop)

def Ready (x : Row) (a : Int) := Base x a 47 ∧ word x a 8=120

def request (x : Row) (a : Int) (j : Nat) :=
  run x (11*j) (a+7)=false ∧ run x (11*j) (a+8)=true

def firstRequest (x : Row) (a : Int) (j : Nat) :=
  request x a j ∧ ∀ k<j, ¬request x a k

def Waiting (x : Row) (a : Int) := Band x (a+5) 52 11 (hold 0)
def Call (x : Row) (a : Int) := Base x a 47 ∧ word x a 9=376
def Good (x : Row) (a : Int) := Waiting x a ∨ Call x a

variable {x : Row} {a : Int}

theorem shrink (x : Row) (a : Int) (n k : Nat) (h : k≤n) :
    word x a n%2^k=word x a k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases u : i<k
  · rw [decide_eq_true u,Bool.true_and,word_bit _ _ (by omega),word_bit _ _ u]
  rw [decide_eq_false u,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem readyOfBase (h : Base x (a+8) 55) : Ready x a := by
  constructor
  · intro i hi
    rw [h i (by omega)]
    congr 1
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : i<8
  · have f : ∀ k : Fin 8,bit (47+↑k.val)=(120:Nat).testBit k.val := by decide +kernel
    rw [word_bit _ _ u,h _ (by omega),show 55+(a+↑i-(a+8))=47+↑i by omega]
    exact f ⟨i,u⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 120<2^8 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem Ready.extend (h : Ready x a) : Base x (a+5) 52 := by
  intro i hi
  by_cases u : i<a
  · rw [h.1 i u]
    congr 1
    omega
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=a+↑k := ⟨(i-a).toNat,by omega⟩
  have f : ∀ j : Fin 5,(120:Nat).testBit j.val=bit (47+↑j.val) := by decide +kernel
  rw [←word_bit x a (show k<8 by omega),h.2,show 52+(a+↑k-(a+5))=47+↑k by omega]
  exact f ⟨k,by omega⟩

theorem shifted (h : Base x (a+5) 52) :
    Base x a 47 ∧ word x a 9=24+32*(word x (a+5) 11%16) := by
  constructor
  · intro i hi
    rw [h _ (by omega)]
    congr 1
    omega
  have e : word x (a+5) 11%16=word x (a+5) 4 := shrink x (a+5) 11 4 (by decide)
  rw [e,word,h _ (by omega),word,h _ (by omega),word,h _ (by omega),
    word,h _ (by omega),word,h _ (by omega),
    show 52+(a-(a+5))=(47:Int) by omega,
    show 52+(a+1-(a+5))=(48:Int) by omega,
    show 52+(a+1+1-(a+5))=(49:Int) by omega,
    show 52+(a+1+1+1-(a+5))=(50:Int) by omega,
    show 52+(a+1+1+1+1-(a+5))=(51:Int) by omega,
    show a+1+1+1+1+1=a+5 by omega]
  change 0+2*(0+2*(0+2*(1+2*(1+2*word x (a+5) 4))))=_
  omega

theorem Ready.good (h : Ready x a) : Good x a := by
  have e : word x a 9%256=120 := (crop x a 8).trans h.2
  have z := (shifted h.extend).2
  by_cases g : word x a 9=376
  · exact .inr ⟨h.1,g⟩
  exact .inl ⟨h.extend,(classify ⟨word x (a+5) 11,short ..⟩).1 (by dsimp;omega)⟩

theorem Waiting.words (h : Waiting x a) :
    word x a 9=120 ∨ word x a 9=504 := by
  have z := (shifted h.1).2
  have e := (classify ⟨word x (a+5) 11,short ..⟩).2.1 h.2
  dsimp only at e
  omega

theorem Good.armed (h : Good x a) : Armed x a := by
  have e : word x a 9%16=word x a 4 := shrink x a 9 4 (by decide)
  rcases h with h|h
  · have w := h.words
    exact ⟨(shifted h.1).1,by omega⟩
  rw [h.2] at e
  exact ⟨h.1,e.symm⟩

theorem Ready.armed (h : Ready x a) : Armed x a := h.good.armed

theorem Waiting.later (h : Waiting x a) : Good (run x 11) a := by
  have u (t : Nat) (ht : t≤11) : Band (run x t) (a+5) (52+39*↑t) 11 (hold t) := by
    induction t with
    | zero => exact h
    | succ t ih =>
      have v := (ih (by omega)).next (fixed (by decide) (wait ⟨t,by omega⟩))
      rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show (52:Int)+39*↑t+39=52+39*↑(t+1:Nat) by omega] at v
      exact v
  have f := (u 11 (by decide)).phase (r:=52) (by decide)
  rcases (classify ⟨word (run x 11) (a+5) 11,short ..⟩).2.2 f.2 with v|v
  · exact .inl ⟨f.1,v⟩
  have z := shifted f.1
  dsimp only at v
  exact .inr ⟨z.1,by rw [z.2,v]⟩

theorem Call.launch (h : Call x a) : word (run x 11) a 4=0 := by
  have u (t : Nat) (ht : t≤11) : Band (run x t) a (47+39*↑t) 9 (spark t) := by
    induction t with
    | zero =>
      refine ⟨h.1,?_⟩
      rw [run,h.2]
      decide
    | succ t ih =>
      have v := (ih (by omega)).next (fixed (by decide) (emit ⟨t,by omega⟩))
      rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
        show (47:Int)+39*↑t+39=47+39*↑(t+1:Nat) by omega] at v
      exact v
  rw [←shrink _ _ 9 4 (by decide)]
  exact emitted ⟨word (run x 11) a 9,short ..⟩ (u 11 (by decide)).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Port
