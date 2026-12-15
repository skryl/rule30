import Rule30.TwoColumnTwinWires

/-! At a delayed halt the physical firing date identifies both
the counted register and its initial value, without knowing capacity. -/
namespace Rule30.Two.Column.Path.Twin
open Ray (Table State)
variable (p : Table 1) (s : State 1) {h : Nat}

def date (isX : Bool) (n : Nat) := 39*n + if isX then 79 else 92

theorem inject (a b : Bool) (i j : Nat) :
    date a i=date b j ↔ a=b ∧ i=j := by
  cases a <;> cases b <;> simp [date] <;> omega

private theorem tap {b : Nat} (v : h+1<b) (g : 2≤b) :
    let j := 3*(h+1)+6
    input p s b j=directX p s (h+1) ∧ input p s b (j+1)=directY p s (h+1) := by
  have c := total s.pc g (h:=h) (by omega)
  have e : 3*(h+1)+6=count s.pc b (h+2) := by omega
  have a := active s.pc b (h+2) 0 (by rw [two _ v];decide)
  have d := active s.pc b (h+2) 1 (by rw [two _ v];decide)
  dsimp only
  rw [e,input,input]
  rw [Nat.add_zero] at a
  rw [a,d]
  simp only [late s.pc v,List.getElem_cons_zero,List.getElem_cons_succ,Option.elim_some,
    axisX,axisY,and_self]

theorem read (v : h+1<capacity s) :
    let x := Stream.encode.row (program p s)
    let q := s.pc
    let r := other q
    (detector.fires (run x (date true (h+1))) ↔
      p q=.decX q r ∧ s.x=h+1 ∧ p r=.halt) ∧
    (detector.fires (run x (date false (h+1))) ↔
      p q=.decY q r ∧ s.y=h+1 ∧ p r=.halt) := by
  dsimp only [program]
  rw [(installed _ _ _ _).mpr (cutoff _ _),initial]
  have u := tap p s v (by omega)
  rw [show date true (h+1)=13*(3*(h+1)+6)+1 by simp [date];omega,
    show date false (h+1)=13*(3*(h+1)+6+1)+1 by simp [date];omega,
    testAt,testAt,u.1,u.2]
  simp [Trial.accept,directX,directY,and_assoc]

theorem value (n : Nat) (v : 0<n) :
    let x := Stream.encode.row (program p s)
    let q := s.pc
    let r := other q
    (detector.fires (run x (date true n)) ↔ p q=.decX q r ∧ s.x=n ∧ p r=.halt) ∧
    (detector.fires (run x (date false n)) ↔ p q=.decY q r ∧ s.y=n ∧ p r=.halt) := by
  by_cases l : n<capacity s
  · cases n with
    | zero => omega
    | succ n => exact read p s l
  have e : 2≤capacity s := by
    rw [capacity,Nat.pow_succ]
    have : 0<2^(max s.x s.y).log2 := Nat.two_pow_pos _
    omega
  have no (a : Bool) : ¬ detector.fires (run (Stream.encode.row (program p s)) (date a n)) := by
    intro g
    obtain ⟨j,u,l⟩ := (allTicks (input p s (capacity s)) (date a n)).mp (by
      rw [program,(installed _ _ _ _).mpr (cutoff _ _)] at g
      exact g)
    have k : j<count s.pc (capacity s) (capacity s+1) := by
      by_cases z : j<count s.pc (capacity s) (capacity s+1)
      · exact z
      have m : run (Stream.encode.row (program p s)) (13*j) 0=true := by
        rw [(Stream.stream _).2,List.getElem?_eq_none]
        · rfl
        rw [program,prepared,code,bits,List.length_map,List.length_range]
        omega
      rw [program,(installed _ _ _ _).mpr (cutoff _ _),initial,← Nat.add_zero (13*j),
        Column.read _ _ _ (by decide)] at m
      simp only [Trial.accept,Bool.and_eq_true] at l
      simp [Trial.bit,l.1.1.1.1] at m
    rw [size _ e] at k
    cases a <;> simp [date] at u <;> omega
  have f := fits s
  unfold covers at f
  simp [no,show s.x≠n by omega,show s.y≠n by omega]

end Rule30.Two.Column.Path.Twin
