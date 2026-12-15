import Rule30.Plan.Pass

/-! At slots zero and one the program writes 00 and 11 respectively.
Slot two is the marked read. The unmarked execution can run forever. -/
namespace Rule30.ForwardLoom.PairRead
open CTS

abbrev Word := List Bool
abbrev Phase := Fin 4

def prog : Program where
  size := 4
  positive := by decide
  rules p := if p.val=0 then [false,false] else if p.val=1 then [true,true] else []

def goal : Plan.Target where
  prog := prog
  mark := ⟨2, by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    dsimp [prog]
    split
    · decide
    split <;> decide

def cfg (p : Phase) (w : Word) : Config prog := ⟨p,w⟩
def Reach (p : Phase) (w : Word) := Halts next goal.marked (cfg p w)

theorem pop (p : Phase) (b : Bool) (w : Word) :
    Reach p (b::w) ↔ (p=2 ∧ b=true) ∨ Reach (p+1) (w++goal.emit p b) := by
  have step : next (cfg p (b::w))=cfg (p+1) (w++goal.emit p b) := by
    cases b <;> simp [cfg,next,Plan.Target.emit] <;> first | rfl | exact ⟨rfl,rfl⟩
  have mark : goal.marked (cfg p (b::w)) ↔ p=2 ∧ b=true := by
    simp only [Plan.Target.marked,cfg,List.head?_cons,Option.some.injEq]
    rfl
  rw [Reach,Reach,Halts,Halts,←step,←mark]
  constructor
  · rintro ⟨_|k,h⟩
    · exact Or.inl h
    exact Or.inr ⟨k,h⟩
  rintro (h|⟨k,h⟩)
  · exact ⟨0,h⟩
  exact ⟨k+1,h⟩

theorem empty (p : Phase) : ¬Reach p [] := by
  rintro ⟨t,h⟩
  induction t with
  | zero => cases h.2
  | succ t ih => exact ih h

def zero : Word := [false,false]
def one : Word := [true,true]
def unit : Word := zero++one

def copies (a : Word) : Nat → Word
  | 0 => []
  | n+1 => a++copies a n

theorem copies_add (a : Word) (n : Nat) : copies a n++a=copies a (n+1) := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.append_assoc,ih];rfl

theorem silent (p : Phase) (n : Nat) : ¬Reach p (copies zero n) := by
  induction n generalizing p with
  | zero => exact empty p
  | succ n ih =>
    simp only [copies,zero,List.cons_append,List.nil_append,pop,Plan.Target.emit,ite_false,
      List.append_nil,Bool.false_eq_true,and_false,false_or]
    exact ih _

def cycle (n : Nat) := cfg 2 (copies unit (n+1))

theorem returnCycle (n : Nat) : iterateSource next (cycle n) 4=cycle n := by
  simp [cycle,copies,unit,zero,one,iterateSource,cfg,next,prog,show (3:Fin 4).val=3 by decide]
  exact copies_add unit n

theorem unmarked (n : Nat) : ¬Reach 2 (copies unit (n+1)) := by
  rintro ⟨t,h⟩
  change goal.marked (iterateSource next (cycle n) t) at h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => cases h.2
    | 1 => cases h.2
    | 2 =>
      have f := congrArg Fin.val h.1
      simp [cycle,copies,unit,zero,one,iterateSource,cfg,next,prog,goal,show (3:Fin 4).val=3 by decide] at f
    | 3 =>
      have f := congrArg Fin.val h.1
      simp [cycle,copies,unit,zero,one,iterateSource,cfg,next,prog,goal,show (3:Fin 4).val=3 by decide] at f
    | k+4 =>
      have g : goal.marked (iterateSource next (iterateSource next (cycle n) 4) k) := by
        simpa only [show k+4=4+k by omega,Nat.succ_add,Nat.zero_add,iterateSource] using h
      rw [returnCycle] at g
      exact ih _ (by omega) g

theorem strikes (n : Nat) : Reach 0 (copies unit (n+1)) :=
  ⟨2,rfl,rfl⟩

end Rule30.ForwardLoom.PairRead
