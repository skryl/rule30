import Rule30.ForwardLoomEmptyOdd

/-! On the even slots a surviving 11 in slot zero writes 0011.
All other pairs disappear. The starting slot of the surviving
suffix decides whether it drains or recurs. -/
namespace Rule30.ForwardLoom.PairRead.Empty

def Even (p : Phase) := p=0 ∨ p=2

theorem shifted {p : Phase} (h : Even p) : Even (p+2) := by
  rcases h with rfl|rfl
  · exact Or.inr rfl
  exact Or.inl rfl

theorem evenFinish (p : Phase) (h : Even p) (w : Word) : Even (finish p w) := by
  induction w generalizing p with
  | nil => exact h
  | cons b w ih => exact ih _ (shifted h)

def write (p : Phase) (b : Bool) : Nat := if p=0 ∧ b=true then 1 else 0

def total (p : Phase) : Word → Nat
  | [] => 0
  | b::w => write p b+total (p+2) w

theorem evenPair (p : Phase) (h : Even p) (b : Bool) (w : Word) :
    stops p (pair b++w) ↔ stops (p+2) (w++copies unit (write p b)) := by
  rcases h with rfl|rfl <;> cases b <;>
    simp only [pair,List.cons_append,List.nil_append,pop] <;>
    simp [Plan.Target.emit,goal,prog,write,copies,unit,one,zero,
      show (3:Fin 4).val=3 by decide,show (2:Fin 4).val=2 by decide] <;> rfl

theorem append (p : Phase) (b : Bool) (n : Nat) :
    copies unit n ++ copies unit (write p b) = copies unit (n+write p b) := by
  rw [write]
  split
  · rw [show copies unit 1=unit from rfl]
    exact copies_add unit n
  simp [copies]

theorem evenPass (p : Phase) (h : Even p) (w : Word) (n : Nat) :
    stops p (expand w++copies unit n) ↔ stops (finish p w) (copies unit (n+total p w)) := by
  induction w generalizing p n with
  | nil => simp [expand,finish,total]
  | cons b w ih =>
    rw [expand,List.flatMap_cons,List.append_assoc,evenPair _ h _,List.append_assoc,append]
    rw [show w.flatMap pair=expand w from rfl,ih _ (shifted h),finish,total,Nat.add_assoc]

theorem consumes (n : Nat) : stops 0 (copies unit n) := by
  induction n with
  | zero => exact blank _
  | succ n ih =>
    rw [copies,show unit=pair false++pair true from rfl,List.append_assoc,
      evenPair _ (Or.inl rfl),show write 0 false=0 by decide,
      show copies unit 0=[] from rfl,List.append_nil,show (0:Phase)+2=2 by decide,
      evenPair _ (Or.inr rfl),show write 2 true=0 by decide,
      show copies unit 0=[] from rfl,List.append_nil]
    exact ih

theorem criterion (p : Phase) (h : Even p) (w : Word) :
    stops p (expand w) ↔ total p w=0 ∨ finish p w=0 := by
  have a := evenPass p h w 0
  rw [show copies unit 0=[] from rfl,List.append_nil,Nat.zero_add] at a
  rw [a]
  rcases evenFinish p h w with e|e <;> rw [e]
  · exact iff_of_true (consumes _) (Or.inr rfl)
  cases total p w with
  | zero => exact iff_of_true (blank _) (Or.inl rfl)
  | succ n => exact iff_of_false (live _) (by simp)

end Rule30.ForwardLoom.PairRead.Empty
