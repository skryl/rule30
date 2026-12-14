import Rule30.WatchTransport

/-!
A ten-pass block consumes exactly one copy of 1992. The condition
on the remaining word is just an odd low bit. Two smaller classes
of odd words carry one bit, complemented at each crossing.
-/
namespace Rule30.Watched.Control.Twelve

open Store

def allowed : List Bool → Nat → Bool
  | [],_ => true
  | c::cs,x => (c || !x.testBit 0) && allowed cs (tick c x)

theorem certified {x n : Nat} {s : List Nat} {test : Nat → Bool} (bits : List Bool)
    (hn : 0<n) (h : x%2^n∈s) (a : Banks.check n test bits s=true) :
    allowed bits x=true ∧ test (feed bits x%2^n)=true := by
  induction bits generalizing x s with
  | nil => exact ⟨rfl,List.all_eq_true.mp a _ h⟩
  | cons c cs ih =>
    rw [Banks.check,Bool.and_eq_true] at a
    have b : (c || !x.testBit 0)=true := by
      rw [initial x n 0 hn]
      cases e : c
      · have i := a.1
        rw [e,Bool.false_or,List.all_eq_true] at i
        exact i _ h
      rfl
    rw [allowed,b,Bool.true_and,feed]
    exact ih (Banks.expanded h c) a.2

theorem append (cs ps : List Bool) (x : Nat) :
    allowed (cs++ps) x=(allowed cs x && allowed ps (feed cs x)) := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => rw [List.cons_append,allowed,allowed,feed,ih,Bool.and_assoc]

theorem permitted (r x : Nat) : allowed (plan (commands r)) x=safe r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [safe,commands,List.replicate_succ,Replay.legal,plan,List.flatMap_cons,append,opcode]
    rw [show allowed (op 2) x=(!x.testBit 0) by simp [allowed,op,List.replicate_succ]]
    exact congrArg (fun b => (!x.testBit 0 && b)) (ih (act 2 x))

theorem combined (r t x : Nat) :
    safe (r+t) x=(safe r x && safe t (go r x)) ∧ go (r+t) x=go t (go r x) := by
  have a : commands (r+t)=commands r++commands t := by
    induction r with
    | zero => rw [Nat.zero_add];rfl
    | succ r ih =>
      rw [Nat.succ_add,commands,List.replicate_succ,commands,List.replicate_succ,List.cons_append]
      exact congrArg (List.cons 2) ih
  have e : plan (commands (r+t))=plan (commands r)++plan (commands t) := by
    rw [a];simp [plan]
  rw [←permitted,←permitted r,←permitted t,go,go,e,append,Store.append]
  exact ⟨rfl,rfl⟩

def move (x : Nat) := go 10 (block x)
def pattern (q : Bool) : Nat := if q then 5439 else 5975
def Tag (x : Nat) (q : Bool) : Prop := x%2^13=pattern q

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
private theorem odd_check :
    Banks.check 13 (fun i => i.testBit 0) (plan (commands 10)) [6088]=true := by
  decide +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 6000 in
private theorem tag_check : ∀ q : Bool,
    Banks.check 25 (fun i => i%8192==pattern (!q)) (plan (commands 10)) [block (pattern q)]=true := by
  decide +kernel

variable {x : Nat} {q : Bool}

theorem consume (h : x.testBit 0=true) :
    safe 10 (block x)=true ∧ (move x).testBit 0=true := by
  have a : block x%2^13∈[6088] := by
    have f : x%2=1 := by simpa using h
    simp only [List.mem_singleton]
    unfold block
    omega
  obtain ⟨v,u⟩ := certified _ (by decide) a odd_check
  rw [permitted] at v
  exact ⟨v,(initial (move x) 13 0 (by decide)).trans u⟩

theorem Tag.odd (h : Tag x q) : x.testBit 0=true := by
  rw [Match.same (n:=13) h _ (by decide)]
  cases q <;> decide

theorem Tag.value (h : Tag x q) : x.testBit 3=q := by
  rw [Match.same (n:=13) h _ (by decide)]
  cases q <;> decide

theorem Tag.step (h : Tag x q) : Tag (move x) (!q) := by
  have a : block x%2^25∈[block (pattern q)] := by
    unfold Tag at h
    simp only [List.mem_singleton,←h]
    unfold block
    omega
  have u := (certified _ (by decide) a (tag_check q)).2
  have z : move x%2^25%8192=pattern (!q) := beq_iff_eq.mp u
  unfold Tag
  omega

end Rule30.Watched.Control.Twelve
