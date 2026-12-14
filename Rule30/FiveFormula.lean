import Rule30.FiveRun

/-!
A direct width-five branching program compiler. The switch instruction
contains a single raw copy of an input bit. Constant instructions and
copies of individual variables are the only inputs used by the compiler.
-/
namespace Rule30.Pulse.Five
open Rule30.Packet

variable {α : Type}

inductive Instruction (α : Type)
  | a | b | c
  | test (x : α)

open Instruction
def issue (v : α → Bool) : Instruction α → Op
  | .a => none
  | .b => some false
  | .c => some true
  | .test x => some (v x)

abbrev Program (α : Type) := List (Instruction α)

def start (p : Program α) (v : α → Bool) (s : State) :=
  seed (fun _ => false) 3 (p.map (issue v)) s

def execute (v : α → Bool) (p : Program α) (s : State) :=
  perm (p.map (issue v)) s

theorem execute_append (v : α → Bool) (p q : Program α) (s : State) :
    execute v (p++q) s = execute v p (execute v q s) := by
  rw [execute,List.map_append,append];rfl

theorem run_program (v : α → Bool) (p : Program α) (s : State) :
    Has (run (start p v s) (ticks 3 p.length+4))
      ((ticks 3 p.length:Int)+1) 5 (word (execute v p s)) := by
  simpa [start,execute] using result (p.map (issue v)) s

/-- The variable in each test instruction is written at a specified site. -/
theorem literal (v : α → Bool) (p q : Program α) (s : State) (x : α) :
    start (p++test x::q) v s ((width 3 p.length:Int)+8) = v x := by
  simpa [start,issue] using test_site (fun _ => false) 3 (p.map (issue v))
    (q.map (issue v)) s (v x)

/-- Each initial site is constant, or it is a copy of a single variable. -/
def Simple (f : (α → Bool) → Bool) :=
  (∃ bit, ∀ v, f v = bit) ∨ (∃ x, ∀ v, f v = v x)

private theorem single (q : Instruction α) (i : Nat) :
    Simple (fun v => (bits (issue v q)).testBit i) := by
  cases q with
  | test x =>
    by_cases e : i = 8
    · exact Or.inr ⟨x,fun v => by simpa only [if_pos e] using switch (v x) i⟩
    exact Or.inl ⟨(bits (some false)).testBit i,fun v => by simpa only [if_neg e] using switch (v x) i⟩
  | a => exact Or.inl ⟨(bits none).testBit i,fun _ => rfl⟩
  | b => exact Or.inl ⟨(bits (some false)).testBit i,fun _ => rfl⟩
  | c => exact Or.inl ⟨(bits (some true)).testBit i,fun _ => rfl⟩

private theorem layout (left : (α → Bool) → Row) (hl : ∀ i, Simple (fun v => left v i))
    (p : Program α) (m : Nat) (s : State) (i : Int) :
    Simple (fun v => seed (left v) m (p.map (issue v)) s i) := by
  induction p generalizing left m i with
  | nil =>
    by_cases lt : i < 0
    · simpa only [List.map_nil,seed,if_pos lt] using hl i
    simp only [List.map_nil,seed,if_neg lt]
    exact Or.inl ⟨_,fun _ => rfl⟩
  | cons q p ih =>
    let next (v : α → Bool) := prev (left v) m (issue v q)
    have ok (j : Int) : Simple (fun v => next v j) := by
      by_cases lt : j+distance m < 0
      · simpa only [next,prev,block,if_pos lt] using hl (j+distance m)
      simpa only [next,prev,block,if_neg lt] using single q (j+distance m).toNat
    exact ih next ok (m+distance m) (i-distance m)

theorem simple (p : Program α) (s : State) (i : Int) : Simple (fun v => start p v s i) :=
  layout (fun _ _ => false) (fun _ => Or.inl ⟨false,fun _ => rfl⟩) p 3 s i

theorem finite (p : Program α) (v : α → Bool) (s : State) (j : Int)
    (off : j < 0 ∨ (↑(width 3 p.length):Int)+10 ≤ j) : start p v s j = false :=
  outside 3 _ _ _ (by simpa using off)

inductive Formula (α : Type)
  | atom (x : α)
  | zero
  | neg (f : Formula α)
  | both (f g : Formula α)

namespace Formula

def eval (v : α → Bool) : Formula α → Bool
  | atom x => v x
  | zero => false
  | neg f => !(f.eval v)
  | both f g => f.eval v && g.eval v

def depth : Formula α → Nat
  | atom _ | zero => 0
  | neg f => f.depth+1
  | both f g => max f.depth g.depth+1

def rotate : Bool → Program α
  | false => [a,b,a,b,c]
  | true => [b,b,a,b,b,a]

def ask (x : α) : Bool → Program α
  | false => [a,b,test x,test x,a,b,c,test x,test x]
  | true => [b,c,test x,test x,a,test x,b,test x,a]

def wrap (q : Instruction α) (p : Program α) : Program α := [q]++p++[q]

def compile : Formula α → Bool → Program α
  | zero, _ => []
  | atom x, rev => ask x rev
  | neg f, rev => rotate rev ++ compile f (!rev)
  | both f g, false =>
    wrap c (compile f false) ++ wrap a (compile g false) ++
      wrap c (compile f true) ++ wrap a (compile g true)
  | both f g, true =>
    wrap a (compile g false) ++ wrap c (compile f false) ++
      wrap a (compile g true) ++ wrap c (compile f true)

/-- False selects the cycle (0 3 4 2 1), true selects its inverse. -/
def effect (rev yes : Bool) (s : State) : State :=
  if yes then (if rev then [1,2,4,0,3][s.val]! else [3,0,1,4,2][s.val]!) else s

private theorem constant (v : α → Bool) (rev : Bool) (s : State) :
    execute v (rotate rev) s = effect rev true s := by
  cases rev <;> simp only [execute,rotate,List.map_cons,List.map_nil,issue] <;>
    decide +revert +kernel

private theorem read (v : α → Bool) (x : α) (rev : Bool) (s : State) :
    execute v (ask x rev) s = effect rev (v x) s := by
  cases rev <;> simp only [execute,ask,List.map_cons,List.map_nil,issue] <;>
    cases v x <;> decide +revert +kernel

private theorem invert (s : State) (rev u : Bool) :
    effect rev true (effect (!rev) u s) = effect rev (!u) s := by
  decide +revert +kernel

private def tr (q : Op) (rev u : Bool) (s : State) :=
  act q (effect rev u (act q s))

private theorem comm (s : State) (u v : Bool) :
    tr (some true) false u (tr none false v
       (tr (some true) true u (tr none true v s))) = effect false (u && v) s ∧
    tr none false v (tr (some true) false u
       (tr none true v (tr (some true) true u s))) = effect true (u && v) s := by
  decide +revert +kernel

private theorem unit (v : α → Bool) (q : Instruction α) (s : State) :
    execute v [q] s = act (issue v q) s := by rfl

/-- The compiler implements either orientation of the cycle, conditioned
on an arbitrary Boolean formula, for every initial register state. -/
theorem correct (v : α → Bool) (f : Formula α) (rev : Bool) (s : State) :
    execute v (compile f rev) s = effect rev (eval v f) s := by
  induction f generalizing s rev with
  | zero => rfl
  | atom x => exact read v x rev s
  | neg f ih =>
    rw [compile,execute_append,constant,ih,eval,invert]
  | both f g ih jh =>
    cases rev
    · simp only [compile,wrap,execute_append,unit,ih,jh,issue,eval]
      exact (comm s (eval v f) (eval v g)).1
    · simp only [compile,wrap,execute_append,unit,ih,jh,issue,eval]
      exact (comm s (eval v f) (eval v g)).2

theorem size (f : Formula α) (rev : Bool) :
    (compile f rev).length + 3 ≤ 12 * 4^f.depth := by
  induction f generalizing rev with
  | zero => simp [compile,depth]
  | atom x => cases rev <;> simp [compile,ask,depth]
  | neg f ih =>
    have h := ih (!rev)
    rw [compile,List.length_append,depth,Nat.pow_succ]
    have w : (rotate (α:=α) rev).length ≤ 6 := by cases rev <;> simp [rotate]
    have a : 0 < 4^f.depth := Nat.pow_pos (by decide)
    omega
  | both f g ih jh =>
    have i := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_left f.depth g.depth)
    have j := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_right f.depth g.depth)
    have a := ih false; have b := ih true; have c := jh false; have d := jh true
    cases rev <;> simp only [compile,wrap,List.length_append,List.length_cons,List.length_nil,
      depth,Nat.pow_succ] <;> omega

/-- A single physical site returns the formula value. The initial state,
positions of all switches and the sampling time are independent of v. -/
theorem physical (f : Formula α) (v : α → Bool) :
    let p := compile f false
    let t := ticks 3 p.length
    run (start p v 0) (t+4) ((t:Int)+5) = eval v f := by
  have hit := run_program v (compile f false) 0 4 (by decide)
  rw [correct] at hit
  have point (u : Bool) : (word (effect false u 0)).testBit 4 = u := by decide +revert +kernel
  rw [point] at hit
  dsimp only
  rw [hit]
  congr 1

end Formula
end Rule30.Pulse.Five
