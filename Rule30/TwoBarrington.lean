import Rule30.TwoBarringtonGate

/-!
Compile any formula, including bounded reachability on a finite
two-counter graph. Target the decrement cycle from register 1.
The accepting register is 0. Every command is a literal or constant.
-/
namespace Rule30.Two.Barrington
open Pulse.Five (Formula)
open Feedback.Five (State eval)
variable {α : Type}

def target (q : Cycle) (n : Bool) := if n then q.rev else q

def trail (q : Cycle) (n : Bool) : Script α := if n then fixed q else []

def compile : Formula α → Cycle → Bool → Script α
  | .zero,q,n => trail q n
  | .atom x,q,n => test x q n
  | .neg f,q,n => compile f q (!n)
  | .both f g,q,n =>
    let leftCycle := (target q n).pair.1
    let rightCycle := (target q n).pair.2
    compile f leftCycle false ++ compile g rightCycle false ++ compile f leftCycle.rev false ++
      compile g rightCycle.rev false ++ trail q n

theorem close (v : α → Bool) (q : Cycle) (n x : Bool) (s : State) :
    runPins v (trail q n) ((target q n).effect x s)=q.effect (x ^^ n) s := by
  cases n
  · rw [Bool.xor_false];rfl
  rw [trail,if_pos rfl,fixed_ok,target,if_pos rfl,Cycle.invert,Bool.xor_true]

theorem correct (f : Formula α) (v : α → Bool) (q : Cycle) (n : Bool) (s : State) :
    runPins v (compile f q n) s=q.effect (f.eval v ^^ n) s := by
  induction f generalizing q n s with
  | zero => exact close v q n false s
  | atom x => exact test_ok v x q n s
  | neg f ih =>
    rw [compile,ih,Formula.eval,show (f.eval v ^^ !n)=((!f.eval v) ^^ n)
      by cases f.eval v <;> cases n <;> rfl]
  | both f g ih jh =>
    simp only [compile,join,ih,jh,Bool.xor_false]
    rw [Cycle.commutator,close,Formula.eval]

theorem trail_cost (q : Cycle) (n : Bool) :
    (trail (α:=α) q n).length≤8 := by
  cases n
  · simp [trail]
  exact fixed_cost q

theorem cost (f : Formula α) (q : Cycle) (n : Bool) :
    (compile f q n).length+3≤13*4^rank f := by
  induction f generalizing q n with
  | zero =>
    rw [compile,rank]
    have h := trail_cost (α:=α) q n
    omega
  | atom x =>
    rw [compile,rank]
    have h := test_cost q n x
    omega
  | neg f ih => exact ih _ _
  | both f g ih jh =>
    let leftCycle := (target q n).pair.1
    let rightCycle := (target q n).pair.2
    have h := trail_cost (α:=α) q n
    have i := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_left (rank f) (rank g))
    have j := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_right (rank f) (rank g))
    have u := ih leftCycle false
    have w := ih leftCycle.rev false
    have d := jh rightCycle false
    have e := jh rightCycle.rev false
    dsimp only [leftCycle,rightCycle] at u w d e
    simp only [compile,List.length_append,rank,Nat.pow_succ]
    omega

theorem depth_cost (f : Formula α) (q : Cycle) (n : Bool) :
    (compile f q n).length≤10*4^f.depth+8*n.toNat := by
  induction f generalizing q n with
  | zero =>
    rw [compile,Formula.depth]
    have h := trail_cost (α:=α) q n
    omega
  | atom x =>
    rw [compile,Formula.depth]
    have h := test_cost q n x
    omega
  | neg f ih =>
    rw [compile,Formula.depth,Nat.pow_succ]
    have p : 0<4^f.depth := Nat.pow_pos (by decide)
    have e := ih q (!n)
    cases n <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at * <;> omega
  | both f g ih jh =>
    let leftCycle := (target q n).pair.1
    let rightCycle := (target q n).pair.2
    have h : (trail (α:=α) q n).length≤8*n.toNat := by
      cases n
      · simp [trail]
      exact fixed_cost q
    have i := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_left f.depth g.depth)
    have j := Nat.pow_le_pow_right (by decide : 0 < (4:Nat)) (Nat.le_max_right f.depth g.depth)
    have u := ih leftCycle false
    have w := ih leftCycle.rev false
    have d := jh rightCycle false
    have e := jh rightCycle.rev false
    dsimp only [leftCycle,rightCycle,Bool.toNat_false] at u w d e
    simp only [compile,List.length_append,Formula.depth,Nat.pow_succ]
    omega

def script (f : Formula α) := compile f .ai false
def program (f : Formula α) (v : α → Bool) := (script f).map (read v)

theorem result (f : Formula α) (v : α → Bool) :
    eval (program f v) 1=if f.eval v then 0 else 1 := by
  change runPins v (compile f .ai false) 1=_
  rw [correct,Bool.xor_false]
  cases f.eval v <;> rfl

theorem length (f : Formula α) (v : α → Bool) :
    (program f v).length=(script f).length := List.length_map _

theorem bounds (f : Formula α) :
    (script f).length≤10*4^f.depth ∧ (script f).length+3≤13*4^rank f :=
  ⟨depth_cost f .ai false,cost f .ai false⟩

/-- The command at position i depends on at most one input atom,
even if the final answer depends on all of them. -/
theorem literal (f : Formula α) (i : Nat) :
    (∃ b, ∀ v, (program f v)[i]?=b) ∨
    (∃ x, ∀ v, (program f v)[i]?=some (v x)) := by
  simp only [program,List.getElem?_map]
  cases (script f)[i]? with
  | none => exact Or.inl ⟨none,fun _ => rfl⟩
  | some p =>
    cases p with
    | low => exact Or.inl ⟨some false,fun _ => rfl⟩
    | high => exact Or.inl ⟨some true,fun _ => rfl⟩
    | ask x => exact Or.inr ⟨x,fun _ => rfl⟩

end Rule30.Two.Barrington
