import Rule30.GridRevisitClockRailCounterRestart

/-!
A single static instruction stream, with repeatable live tests. A
test starts a fresh accumulator and writes the nonzero bit into the
marker. Charge instructions read that bit without overwriting it.
A basic arithmetic instruction updates the count and rewrites the
marker. Only basic decrements can be illegal.
-/
namespace Rule30.Grid.Revisit.ClockRail.Machine.Restart
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

abbrev State := Nat × Bool

inductive Op
  | basic (c : Cmd)
  | test (p : Bool)
  | add (p : Bool)
  deriving DecidableEq

def Op.slot : Op → Tape → Tape
  | .basic (u,v),s => Guard.pairLoad u v s
  | .test p,s => pin (room p s)
  | .add p,s => room p s

def Op.width : Op → Nat
  | .basic _ => 1816
  | .test _ => 724
  | .add _ => 713

def Op.ticks : Op → Nat
  | .basic _ => 1275
  | _ => 495

def Op.eval : Op → State → State
  | .basic c,(i,_) => (Machine.step i c,c.2)
  | .test p,(i,_) => ((p != bit i).toNat,bit i)
  | .add p,(i,b) => (i+(p != b).toNat,b)

def Op.ok : Op → State → Prop
  | .basic c,(i,_) => legal i c
  | _,_ => True

def span (v : List Op) := (v.map Op.width).sum
def age (v : List Op) := (v.map Op.ticks).sum

def load : List Op → Tape → Tape
  | [],s => s
  | o::v,s => o.slot (load v s)
def finish : List Op → State → State
  | [],u => u
  | o::v,u => finish v (o.eval u)
def Valid : List Op → State → Prop
  | [],_ => True
  | o::v,u => o.ok u ∧ Valid v (o.eval u)

def At (x : Tape) (n : Nat) (u : State) (s : Tape) :=
  2≤n ∧ Primed x n pulse (15*u.1) (Turn.lead u.2) ∧ drop x n=s

variable {x s : Tape} {n i : Nat} {u : State} {o : Op} {v w : List Op}

theorem perform (a : At x n u (o.slot s)) (h : o.ok u) :
    At (steps x o.ticks) (n+o.width) (o.eval u) s := by
  rcases u with ⟨i,b⟩
  rcases a with ⟨l,g,d⟩
  cases o with
  | basic c => exact ⟨by omega,Guard.write l g d h⟩
  | test p => exact ⟨by omega,branch l g d⟩
  | add p => exact ⟨by omega,charge l g d⟩

theorem execute (a : At x n u (load v s)) (h : Valid v u) :
    At (steps x (age v)) (n+span v) (finish v u) s := by
  induction v generalizing x n u with
  | nil => exact a
  | cons o v ih =>
    rw [Valid] at h
    have r := ih (perform (o:=o) (s:=load v s) a h.1) h.2
    rw [←steps_add,Nat.add_assoc] at r
    exact r

theorem split (v w : List Op) (s : Tape) : load (v++w) s=load v (load w s) := by
  induction v with
  | nil => rfl
  | cons o v ih => rw [List.cons_append,load,ih,load]

theorem append (v w : List Op) (u : State) :
    finish (v++w) u=finish w (finish v u) := by
  induction v generalizing u with
  | nil => rfl
  | cons o v ih => rw [List.cons_append,finish,ih,finish]

theorem valid_append (v w : List Op) (u : State) :
    Valid (v++w) u ↔ Valid v u ∧ Valid w (finish v u) := by
  induction v generalizing u with
  | nil => simp [Valid,finish]
  | cons o v ih => rw [List.cons_append,Valid,ih,Valid,finish,and_assoc]

theorem probe (a : At x n u (load (v++Op.test p::w) s)) (h : Valid v u) :
    let y := steps x (age v+1)
    let z := bit (finish v u).1
    y (n+span v)=z ∧ y (n+span v+1)=z := by
  rw [split] at a
  have g := execute a h
  dsimp only
  rw [steps_add]
  exact contact g.2.1 (s:=room p (load w s)) g.2.2

def amplifier (p : Bool) (k : Nat) := Op.test p :: List.replicate k (Op.add p)

theorem repeatAdd (u : State) (p : Bool) (k : Nat) :
    Valid (List.replicate k (Op.add p)) u ∧
    finish (List.replicate k (Op.add p)) u=(u.1+k*(p != u.2).toNat,u.2) := by
  induction k with
  | zero => simp [Valid,finish]
  | succ k ih =>
    rw [List.replicate_succ',valid_append,append,ih.2,Nat.succ_mul,←Nat.add_assoc]
    exact ⟨⟨ih.1,trivial,trivial⟩,rfl⟩

theorem select (u : State) (p : Bool) (k : Nat) :
    Valid (amplifier p k) u ∧
    finish (amplifier p k) u=((k+1)*(p != bit u.1).toNat,bit u.1) := by
  have r := repeatAdd ((Op.test p).eval u) p k
  rw [amplifier,Valid,finish,r.2,Nat.succ_mul,Nat.add_comm]
  exact ⟨⟨trivial,r.1⟩,rfl⟩

end Rule30.Grid.Revisit.ClockRail.Machine.Restart
