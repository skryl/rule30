import Rule30.DrainFilter

/-! Budget, input length and mark bounds for a single compute pass.
The clock grows no slower than the data. -/
namespace Rule30.Drain
open Plan (Target)

theorem data_count (v : Tape) : sum Token.data v=(bits v).length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases a <;> simp [sum,Token.data,bits] at * <;> omega

theorem bits_append (v w : Tape) : bits (v++w)=bits v++bits w :=
  List.filterMap_append

theorem plain (w : Word) :
    bits (digit w)=w ∧ clocks (digit w)=0 ∧ active (digit w)=0 ∧ marks (digit w)=0 := by
  induction w with
  | nil => simp [bits,digit,clocks,marks,active,sum]
  | cons b w ih =>
    simp [bits,digit,clocks,active,marks,sum,Token.budget,Token.alarm,Token.active] at *
    exact ih

theorem time_letters (n : Nat) :
    bits (List.replicate n (.clock true))=[] ∧
    clocks (List.replicate n (.clock true))=n ∧
    active (List.replicate n (.clock true))=n ∧
    marks (List.replicate n (.clock true))=0 := by
  simp [bits,List.filterMap_replicate,clocks,marks,active,sum_copies,
    Token.budget,Token.active,Token.alarm]

variable (p : Target) (q : p.Phase)

theorem letter (b : Bool) :
    bits (write p q (.bit b))=p.emit q b ∧
    marks (write p q (.bit b))=(if q=p.mark ∧ b=true then 1 else 0) ∧
    clocks (write p q (.bit b))=0 ∧ active (write p q (.bit b))=0 := by
  obtain ⟨h,c,d,e⟩ := plain (p.emit q b)
  simp only [write,bits_append,marks,active,clocks,sum_join] at *
  split <;> simp [h,c,d,e,sum,Token.alarm,Token.active,Token.budget,
    show bits [.warn]=[] by rfl,show bits []=[] by rfl]

theorem one_budget (a : Token) :
    let o:=write p q a
    (bits o).length≤Token.data a*capacity p.width ∧ marks o≤Token.data a ∧
    clocks o=Token.budget a*capacity p.width ∧ active o=clocks o := by
  cases a with
  | warn => simp [write,Token.data,Token.budget,bits,clocks,active,marks,sum]
  | clock b =>
    obtain ⟨h,c,d,e⟩ := time_letters (capacity p.width)
    simp [write,h,c,d,e,Token.data,Token.budget]
  | bit b =>
    have t : (p.emit q b).length ≤ capacity p.width := by
      cases b
      · exact Nat.zero_le _
      · exact Nat.le_trans (p.fits q) (enough _)
    obtain ⟨h,c,d,e⟩ := letter p q b
    simp [h,c,d,e,Token.data,Token.budget,t]
    split <;> decide

theorem budget (v : Tape) (r : Nat) :
    let u := (machine p).out (.compute,q) r v
    (bits u).length ≤ (bits v).length*capacity p.width ∧
    marks u ≤ (bits v).length ∧
    clocks u=clocks v*capacity p.width ∧ active u=clocks u := by
  induction v generalizing r with
  | nil => simp [Machine.out,bits,marks,clocks,active,sum]
  | cons a v ih =>
    dsimp only
    rw [output]
    have f := ih (r+Token.data a)
    have g := one_budget p (move p q r) a
    have e : (bits (a::v)).length=Token.data a+(bits v).length := by
      rw [←data_count,sum,data_count]
    simp only [count,emit,bits_append,List.length_append,e,clocks,active,marks,
      sum_join,sum,Nat.add_mul] at *
    omega

end Rule30.Drain
