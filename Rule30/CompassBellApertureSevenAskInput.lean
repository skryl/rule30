import Rule30.CompassBellApertureSevenAskBus

/-!
Uniform 45-tick binary records. A zero toggles the live state.
A one tests it and clears it, even if the test was negative.
-/
namespace Rule30.Watched.Control.Seven.Edge.Ask

def packet (a : Bool) := if a then [true,false] else [false,false,false]
def blocks (xs : List Bool) := xs.flatMap packet
def next (a b : Bool) := !a && !b

def report (b : Bool) : List Bool → Nat → Bool
  | [],_ => false
  | a::_,0 => a && b
  | a::xs,n+1 => report (next a b) xs n

theorem duration (xs : List Bool) : ((blocks xs).flatMap word).length=45*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [blocks,List.flatMap_cons,List.flatMap_append,List.length_append,
      show ((packet a).flatMap word).length=45 by cases a <;> rfl,
      List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact congrArg (·+45) ih

theorem transfer (a b : Bool) (xs : List Bool) (t : Nat) :
    request b (blocks (a::xs)) t ↔
      (a=true ∧ b=true ∧ t=9) ∨ 45≤t ∧ request (next a b) (blocks xs) (t-45) := by
  rw [blocks,List.flatMap_cons]
  cases a
  · simp only [packet,Bool.false_eq_true,if_false,List.cons_append,List.nil_append,
      request,size,transition,Bool.false_or,Bool.not_not,false_and,next,Bool.not_false,
      Bool.true_and,show t-15-15-15=t-45 by omega,blocks]
    by_cases h : 45≤t
    · simp [h,show ¬t<15 by omega,show ¬t-15<15 by omega,show ¬t-15-15<15 by omega]
    simp [h,show t-15-15<15 by omega]
  simp only [packet,if_true,List.cons_append,List.nil_append,request,size,transition,
    Bool.true_or,Bool.false_or,Bool.false_eq_true,if_false,false_and,true_and,next,
    Bool.not_true,Bool.false_and,show t-30-15=t-45 by omega,blocks]
  by_cases h : 45≤t
  · simp [h,show ¬t<30 by omega,show ¬t-30<15 by omega,show ¬t=9 by omega]
  by_cases y : t<30
  · simp [h,y]
  simp [h,y,show t-30<15 by omega,show ¬t=9 by omega]

theorem pulses (b : Bool) (xs : List Bool) (t : Nat) :
    request b (blocks xs) t ↔ ∃ i,t=45*i+9 ∧ report b xs i=true := by
  induction xs generalizing b t with
  | nil => simp [blocks,request,report]
  | cons a xs ih =>
    rw [transfer,ih]
    constructor
    · rintro (⟨p,q,r⟩|⟨p,i,q,r⟩)
      · exact ⟨0,r,by simp [report,p,q]⟩
      exact ⟨i+1,by omega,r⟩
    rintro ⟨(_|i),u,z⟩
    · simp only [report,Bool.and_eq_true] at z
      exact Or.inl ⟨z.1,z.2,u⟩
    exact Or.inr ⟨by omega,i,by omega,z⟩

def row (b : Bool) (xs : List Bool) := initial b (blocks xs)

theorem alarms (b : Bool) (xs : List Bool) (t : Nat) :
    detector.fires (run (row b xs) t) ↔ ∃ i,t=45*i+13 ∧ report b xs i=true := by
  rw [row,(physical _ _ _).2.2,pulses]
  constructor
  · rintro ⟨l,i,e,p⟩
    exact ⟨i,by omega,p⟩
  rintro ⟨i,e,p⟩
  exact ⟨by omega,i,by omega,p⟩

theorem zeros (b : Bool) (n i : Nat) :
    report b (List.replicate n false++[true]) i=true ↔
      i=n ∧ (if b then n%2=0 else n%2=1) := by
  induction n generalizing b i with
  | zero => cases i <;> cases b <;> simp [report]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    cases i with
    | zero => simp [report]
    | succ i =>
      rw [report,ih]
      cases b <;> simp [next] <;> omega

theorem gaps (m n i : Nat) :
    report false (List.replicate m true++List.replicate n false++[true]) i=true ↔
      n%2=1 ∧ i=m+n := by
  induction m generalizing i with
  | zero => rw [List.replicate_zero,List.nil_append,zeros];simp [and_comm]
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append]
    cases i with
    | zero => simp [report];omega
    | succ i => rw [report,show next true false=false by rfl,ih];omega

theorem delayed (m n t : Nat) :
    let xs := List.replicate m true++List.replicate n false++[true]
    detector.fires (run (row false xs) t) ↔ n%2=1 ∧ t=45*(m+n)+13 := by
  dsimp only
  rw [alarms]
  constructor
  · rintro ⟨i,z,d⟩
    obtain ⟨q,rfl⟩ := (gaps _ _ _).mp d
    exact ⟨q,z⟩
  rintro ⟨q,z⟩
  exact ⟨m+n,z,(gaps _ _ _).mpr ⟨q,rfl⟩⟩

end Rule30.Watched.Control.Seven.Edge.Ask
