import Rule30.QuickIslandsGroveRead
import Rule30.QuickIslandsWritten

/-! Fixed two-bit flags, with two trailing zeroes per letter, use
the existing stationary register as a reusable instruction core. -/
namespace Rule30.Quick.Islands.Grove

def symbol : Letter → Tape
  | .toggle => [true,false,false,false]
  | .test => [false,true,false,false]
  | .idle => [false,false,false,false]

def pack : Data → Tape
  | [] => []
  | a::w => symbol a++pack w

theorem length (w : Data) : (pack w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have l : (symbol a).length=4 := by cases a <;> rfl
    rw [pack,List.length_append,l,ih,List.length_cons];omega

theorem bits (w : Data) (i : Nat) (l : i<w.length) :
    Tag.bit (pack w) (4*i)=decide (cell w i=.toggle) ∧
    Tag.bit (pack w) (4*i+1)=decide (cell w i=.test) ∧
    Tag.bit (pack w) (4*i+2)=false := by
  induction w generalizing i with
  | nil => simp at l
  | cons a w ih =>
    cases i with
    | zero => cases a <;> exact ⟨rfl,rfl,rfl⟩
    | succ i =>
      rw [pack]
      have b : (symbol a).length=4 := by cases a <;> rfl
      have c : cell (a::w) (i+1)=cell w i := by simp [cell]
      have t (k : Nat) (h : 4≤k) :
          Tag.bit (symbol a++pack w) k=Tag.bit (pack w) (k-4) := by
        rw [Tag.bit,Tag.bit,List.getElem?_append_right (by omega),b]
      rw [t _ (by omega),t _ (by omega),t _ (by omega),c,
        show 4*(i+1)-4=4*i by omega, show 4*(i+1)+1-4=4*i+1 by omega,
        show 4*(i+1)+2-4=4*i+2 by omega]
      exact ih i (by simpa using l)

theorem no_direct (w : Data) (j : Nat) : ¬Tag.Direct (pack w) j := by
  rintro ⟨l,a,b⟩
  rw [length] at l
  have e := (bits w (j/4) (by omega)).2.2
  rw [show 4*(j/4)+2=j by omega,b] at e
  contradiction

theorem write0 (w : Data) (i : Nat) (l : i<w.length) :
    (Tag.output (pack w) (4*i)).length=if cell w i=.toggle then 2 else 0 := by
  rw [Tag.output,Tag.original (by rw [length];omega),(bits w i l).1,
    show 4*i%4=0 by omega]
  cases cell w i <;> rfl

theorem write1 (w : Data) (i : Nat) (l : i<w.length) :
    (Tag.output (pack w) (4*i+1)).length=if cell w i=.test then 4 else 0 := by
  rw [Tag.output,Tag.original (by rw [length];omega),(bits w i l).2.1,
    show (4*i+1)%4=1 by omega]
  cases cell w i <;> rfl

theorem ratio (w : Data) (i : Nat) (h : i≤w.length) :
    5*Tag.total (pack w) (4*i)=2*distance w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := ih (by omega)
    have nil (j : Nat) (e : 2≤j%4) : Tag.output (pack w) j=[] := by
      simp [Tag.output,Tag.rule,show j%4≠0 by omega,show j%4≠1 by omega]
    rw [show 4*(i+1)=4*i+1+1+1+1 by omega,
      Tag.count,Tag.count,Tag.count,Tag.count,nil (4*i+2) (by omega),nil (4*i+3) (by omega),
      write0 _ _ h,write1 _ _ h,next_length h]
    cases cell w i <;> simp [out,U,V] <;> omega

theorem ratio_test {w : Data} {i : Nat} (l : i<w.length) (b : cell w i=.test) :
    5*Tag.total (pack w) (4*i+1)=2*distance w i := by
  rw [Tag.count,write0 _ _ l,b]
  exact ratio w i (by omega)

theorem lifted (w : Data) (j : Nat) :
    Tag.Later (pack w) j ↔ ∃ i,hit w i ∧ j=4*i+1 := by
  rw [Tag.Later,length]
  constructor
  · rintro ⟨l,a,b,e⟩
    have q : j/4<w.length := by omega
    have m := (bits w _ q).2.1
    rw [show 4*(j/4)+1=j by omega,b] at m
    have c := of_decide_eq_true m.symm
    have f := ratio_test q c
    rw [show 4*(j/4)+1=j by omega] at f
    exact ⟨_,⟨q,c,by omega⟩,by omega⟩
  rintro ⟨i,⟨l,a,b⟩,rfl⟩
  have := ratio_test l a
  exact ⟨by omega,by omega,by rw [(bits w _ l).2.1,a];rfl,by omega⟩

end Rule30.Quick.Islands.Grove
