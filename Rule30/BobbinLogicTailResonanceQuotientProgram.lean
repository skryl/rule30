import Rule30.BobbinLogicTailResonanceQuotientRenew

/-! Programs with one base-five register. Each step reads only digits
zero and one, changes coefficient and offset, and either jumps or
hands off a terminal tape. Separate hypotheses distinguish an
arbitrary finite unfolding from reusable site words. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 800000

inductive Command (α : Type)
  | finish (word : Tape)
  | advance (m : Fin 6) (d : Nat) (a : α)

variable {α : Type}
abbrev Table (α : Type) := α → Bool → Command α

def Command.code (x : α → Tape) (b : Bool) : Command α → Tape
  | .finish t => make b none t
  | .advance m d a => make b (some m) (next (x a) d)

def compile (f : Table α) : Nat → α → Tape
  | 0,_ => []
  | k+1,a => site 0 fun b => (f a b).code (compile f k) b

def Holds (f : Table α) (x : α → Tape) :=
  ∀a b, match f a b with
    | .finish t => Renew (x a) b none 0 t 0
    | .advance m d j => Renew (x a) b (some m) d (x j) 0

def imageOf (x : α → Tape) (n : Nat) : Command α → State
  | .finish t => ⟨0,t⟩
  | .advance m d a => entry 0 (x a) (d+Rebase.scalar m*n)

def Works (f : Table α) (x : Nat → α → Tape) :=
  ∀k a b n, turns (turn (entry 0 (x (k+1) a) (count n b))) 87 =
    turn (imageOf (x k) n (f a b))

theorem finite (f : Table α) : Works f (compile f) := by
  intro k a b n
  rw [compile]
  cases e : f a b with
  | finish t =>
    have h := result n b 0 (fun i => (f a i).code (compile f k) i)
      none 0 t (by simp [e,Command.code,next,Action.rep])
    simpa only [factor,Nat.zero_mul,Nat.zero_add,imageOf,entry,Action.rep,List.append_nil] using h
  | advance m d j =>
    exact result n b 0 _ (some m) d (compile f k j) (by rw [e];rfl)

theorem closed {f : Table α} {x : α → Tape} (h : Holds f x) :
    Works f (fun _ => x) := by
  intro k a b n
  have z := h a b
  cases e : f a b with
  | finish t =>
    rw [e] at z
    have g := reusable (c:=x a) (m:=none) (t:=t) (p:=0) (b:=b) (d:=0) z n
    simpa only [factor,Nat.zero_mul,Nat.zero_add,imageOf,entry,Action.rep,List.append_nil] using g
  | advance m d j =>
    rw [e] at z
    exact reusable (c:=x a) (m:=some m) (t:=x j) (p:=0) (b:=b) (d:=d) z n

inductive Trace (f : Table α) : α → Nat → Nat → Tape → Prop
  | done {a b t} (n : Nat) (e : f a b=.finish t) :
      Trace f a (count n b) 1 t
  | more {a b m d j k t} (n : Nat) (e : f a b=.advance m d j)
      (u : Trace f j (d+Rebase.scalar m*n) k t) :
      Trace f a (count n b) (k+1) t

variable {f : Table α} {x : Nat → α → Tape} {a : α} {N k : Nat} {t : Tape}

theorem process (w : Works f x) (u : Trace f a N k t) :
    turns (turn (entry 0 (x k a) N)) (87*k) = turn ⟨0,t⟩ := by
  induction u with
  | @done i b t n e =>
    rw [Nat.mul_one,w 0 i b n,e]; rfl
  | @more i b m d j k t n e u ih =>
    rw [Nat.mul_succ,Nat.add_comm (87*k),turns.add,w k i b n,e]
    exact ih

def load (c : Tape) (n : Nat) := Energy.literal 0 (entry 0 c n).ones

theorem setup (c : Tape) (n : Nat) :
    scan 0 (load c n)=entry 0 c n := by rw [load,Energy.install];rfl

theorem binary (w : Works f x) (u : Trace f a N k t) :
    let tape := load (x k a) N
    read tape (stamp tape (1+87*k))=turn ⟨0,t⟩ := by
  dsimp only
  rw [Fifo.exact,setup,turns.add]
  exact process w u

theorem exhaust (w : Works f x) (u : Trace f a N k t) :
    (∃n,line source (load (x k a) N) n=[]) ↔ drains ⟨0,t⟩ := by
  rw [Fifo.halt,setup,Depth.drop _ 1,Depth.drop _ (87*k),Depth.drop ⟨0,t⟩ 1]
  exact congrArg drains (process w u) |>.to_iff

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
