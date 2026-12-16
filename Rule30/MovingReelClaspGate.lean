import Rule30.MovingReelClasp

/-!
One candidate per register token, omitting one mandatory copy
of the tested token. Each remaining tested token offers the
nonzero branch. A final slot always offers the zero branch.
-/
namespace Rule30.MovingReel.Clasp
open Ballot (Code)
open Needle (word current Glyph)

variable {Q : Type}

def offer : Two.Instr Q → Bool
  | .halt => false
  | _ => true

def horizontal (b : Bool) : Glyph Q → Option Bool
  | .x => some b
  | _ => none

def vertical (b : Bool) : Glyph Q → Option Bool
  | .y => some b
  | _ => none

def test (d n z : Bool) (w : List (Glyph Q)) : Code :=
  let u := w.dropLast
  (if d then u.tail.map (horizontal n) else u.dropLast.map (vertical n))++[some z]

variable (p : Q → Two.Instr Q)

def stage : Two.Instr Q → List (Glyph Q) → Code
  | .decX n z => test true (offer (p n)) (offer (p z))
  | .decY n z => test false (offer (p n)) (offer (p z))
  | .incX q | .incY q => test false (offer (p q)) (offer (p q))
  | .halt => test false false false

def gate (w : List (Glyph Q)) :=
  match current w with
  | some q => stage p (p q) w
  | none => []

variable (s : Two.Config Q)

def slot : Nat :=
  match p s.pc with
  | .decX _ _ => if s.x=0 then 2^s.y else 0
  | _ => 2^s.x

theorem present (x : Nat) (a : Glyph Q) : List.replicate (2^x) a≠[] := by
  intro h
  have d := congrArg List.length h
  rw [List.length_replicate,List.length_nil] at d
  exact (Nat.ne_of_gt (Nat.two_pow_pos x)) d

theorem east (n z : Bool) :
    test true n z (word s)=
      List.replicate (2^s.x-1) (some n)++List.replicate (2^s.y) none++[some z] := by
  simp [test,word,vertical,horizontal,List.tail_append_of_ne_nil (present s.x .x)]

theorem south (n z : Bool) :
    test false n z (word s)=
      List.replicate (2^s.x) none++List.replicate (2^s.y-1) (some n)++[some z] := by
  simp [test,word,vertical,horizontal,List.dropLast_append_of_ne_nil (present s.y .y)]

theorem positive {i : Nat} (h : i≠0) : 0<2^i-1 := by
  cases i with
  | zero => contradiction
  | succ i =>
    have := Nat.two_pow_pos i
    rw [Nat.pow_succ];omega

theorem xFirst (n z : Bool) :
    First (test true n z (word s)) (if s.x=0 then 2^s.y else 0)
      (if s.x=0 then z else n) := by
  rw [east]
  by_cases h : s.x=0
  · simp [First,h]
  obtain ⟨i,a⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive h))
  rw [a,List.replicate_succ,if_neg h,if_neg h]
  exact ⟨_,rfl⟩

theorem yFirst (n z : Bool) :
    First (test false n z (word s)) (2^s.x) (if s.y=0 then z else n) := by
  rw [south]
  by_cases h : s.y=0
  · simp [First,h]
  obtain ⟨i,a⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive h))
  rw [a,List.replicate_succ,if_neg h,List.append_assoc]
  exact ⟨_,rfl⟩

theorem priority : First (gate p (word s)) (slot p s) (offer (p (Two.step p s).pc)) := by
  simp only [gate,Needle.pointer,slot,Two.step]
  cases e : p s.pc with
  | incX q | incY q => simpa [stage] using yFirst s (offer (p q)) (offer (p q))
  | halt => simpa [stage,e,offer] using yFirst s false false
  | decX n z =>
    by_cases h : s.x=0 <;> simpa [stage,h] using xFirst s (offer (p n)) (offer (p z))
  | decY n z =>
    by_cases h : s.y=0 <;> simpa [stage,h] using yFirst s (offer (p n)) (offer (p z))

theorem duration : (gate p (word s)).length+1=(word s).length := by
  have l (d n z : Bool) : (test d n z (word s)).length+1=(word s).length := by
    have := Nat.two_pow_pos s.x
    have := Nat.two_pow_pos s.y
    cases d <;> simp [test,Needle.length] <;> omega
  simp only [gate,Needle.pointer]
  cases p s.pc <;> exact l _ _ _

end Rule30.MovingReel.Clasp
