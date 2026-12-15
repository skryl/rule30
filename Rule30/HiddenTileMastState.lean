import Rule30.HiddenTileMastTable

/-! The stored bit and the fixed nineteen-cell detector are both
observed directly on ordinary rows. -/
namespace Rule30.HiddenTile.Mast
open Center (word_bit)
open Center.Reverse (word short crop)
open Acorn (Reads packed)

def detector : Detector :=
  ⟨5,List.ofFn (fun i : Fin 19 => (0x546c4 : Nat).testBit i.val),
    by have h := List.length_ofFn (f:=fun i : Fin 19 => (0x546c4 : Nat).testBit i.val)
       intro k
       rw [k] at h
       contradiction⟩

variable {x : Row} {p z w n : Nat} {b : Bool}

theorem mark :
    detector.fires x ↔ ∀ i : Nat, i<19 → x (5+↑i)=(0x546c4 : Nat).testBit i := by
  simp only [Detector.fires,detector,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l
    exact h ⟨i,by rw [List.length_ofFn];exact l⟩
  rintro h ⟨i,l⟩
  rw [List.length_ofFn] at l
  exact h i l

theorem test (h : Reads x w z) (l : 5+n≤w) :
    probe n z=true ↔ ∀ i : Nat, i<n → x (5+↑i)=(0x546c4 : Nat).testBit i := by
  rw [probe,beq_iff_eq]
  constructor
  · intro e i g
    have f := congrArg (fun k : Nat => k.testBit i) e
    simp only [Nat.testBit_mod_two_pow,decide_eq_true g,Bool.true_and,
      Nat.testBit_shiftRight] at f
    rw [show (5:Int)+↑i=↑(5+i:Nat) by omega,h _ (by omega)]
    exact f
  intro e
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases g : i<n
  · rw [decide_eq_true g,Bool.true_and,Bool.true_and,←h _ (by omega)]
    exact e i g
  rw [decide_eq_false g,Bool.false_and,Bool.false_and]

theorem extend (x : Row) (w : Nat) :
    ∃ d : Bool, Reads x (w+1) (word x 0 w+2^w*d.toNat) := by
  let n := word x 0 (w+1)
  have v : n<2^w*2 := by rw [←Nat.pow_succ];exact short ..
  have a : n%2^w=word x 0 w := crop ..
  have e : n%2^w+2^w*(n/2^w)=n := Nat.mod_add_div ..
  obtain ⟨d,h⟩ : ∃ d : Bool, n=word x 0 w+2^w*d.toNat := by
    by_cases u : n<2^w
    · exact ⟨false,by simp [←a,Nat.mod_eq_of_lt u]⟩
    have u1 : n/2^w=1 := by
      exact Nat.div_eq_of_lt_le (by rw [Nat.one_mul];omega) (by simpa [Nat.mul_comm] using v)
    rw [a,u1] at e
    exact ⟨true,by simpa using e.symm⟩
  refine ⟨d,?_⟩
  intro i hi
  rw [←h,show n=word x 0 (w+1) by rfl,word_bit _ _ hi,Int.zero_add]

def State (b : Bool) (x : Row) (p : Nat) :=
  West x p ∧ member b p (word x 0 (width b))=true

theorem State.read (a : State b x p) (l : p<14) :
    Valid b p (word x 0 (width b)) := closed a.2 l (short ..)

theorem State.hit (a : State b x p) (l : p<14) :
    detector.fires x ↔ b=true ∧ p=9 := by
  have f := (a.read l).2.1
  have h : Reads x (width b) (word x 0 (width b)) := by
    intro i hi
    rw [word_bit _ _ hi,Int.zero_add]
  cases b
  · simp only [Bool.false_eq_true,if_false] at f
    rw [test (n:=8) h (by decide)] at f
    rw [mark]
    constructor
    · intro g
      exact (f.mp fun i v => g i (by omega)).1.elim
    rintro ⟨g,_⟩
    contradiction
  rw [mark]
  exact (test (n:=19) h (by decide)).symm.trans f

theorem State.next (a : State b x p) (l : p<14) :
    State b (step x) ((p+1)%14) := by
  obtain ⟨v,_,e⟩ := a.read l
  rw [word_bit _ _ (by cases b <;> decide),Int.zero_add] at v
  obtain ⟨d,g⟩ := extend x (width b)
  refine ⟨a.1.next l v,?_⟩
  rw [g.next.value,a.1.pin]
  exact e d

theorem State.after (a : State b x 0) (t : Nat) :
    State b (run x t) (t%14) := by
  induction t with
  | zero => exact a
  | succ t ih =>
    rw [run,show (t+1)%14=(t%14+1)%14 by omega]
    exact ih.next (by omega)

theorem State.reports (a : State b x 0) (t : Nat) :
    detector.fires (run x t) ↔ b=true ∧ t%14=9 :=
  (a.after t).hit (by omega)

end Rule30.HiddenTile.Mast
