import Rule30.GridRevisitPulse23RestartWire
import Rule30.GridRevisitPulse23Physical

/-!
An arithmetic block can follow each generated zero bit. Dropping the previous count is explicit. Each following block can supply a fresh independent unary operand and repeat the dispatch without any change to the board.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart

abbrev Block := List Op
abbrev Code := List Block

def action (v : Block) (k : Nat) := value v (k==0).toNat
def switch (v : Block) (s : Tape) := pack (compile v s)
def rays (v : Block) := 177+width v
def ticks (v : Block) := 27+cost v

def answer : Code → Nat → Nat
  | [],k => k
  | v::u,k => answer u (action v k)

def fit : Code → Nat → Prop
  | [],_ => True
  | v::u,k => Legal v (k==0).toNat ∧ fit u (action v k)

def span : Code → Nat
  | [] => 0
  | v::u => rays v+span u

def delay : Code → Nat
  | [] => 0
  | v::u => ticks v+delay u

def load : Code → Tape → Tape
  | [],s => s
  | v::u,s => switch v (load u s)

variable {x s : Tape} {n k : Nat} {v : Block} {u : Code} {b : Bool}

theorem routeCount (h : Counts x n k) (z : drop x n=switch v s)
    (l : Legal v (k==0).toNat) :
    Counts (passes x (ticks v)) (n+rays v) (action v k) ∧
    drop (passes x (ticks v)) (n+rays v)=s := by
  obtain ⟨r,t⟩ := fresh h z
  rw [ticks,passes_add,rays,←Nat.add_assoc]
  exact arithmetic r t l

theorem run (h : Counts x n k) (z : drop x n=load u s) (l : fit u k) :
    Counts (passes x (delay u)) (n+span u) (answer u k) ∧
    drop (passes x (delay u)) (n+span u)=s := by
  induction u generalizing x n k with
  | nil => exact ⟨h,z⟩
  | cons v u ih =>
    obtain ⟨r,t⟩ := routeCount (v:=v) (s:=load u s) h z l.1
    rw [delay,passes_add,span,←Nat.add_assoc,answer]
    exact ih r t l.2

theorem Contact.consume (h : Contact x n b (compile v s)) (l : Legal v b.toNat) :
    Counts (passes x (26+cost v)) (n+rays v) (value v b.toNat) ∧
    drop (passes x (26+cost v)) (n+rays v)=s := by
  rw [passes_add,rays,←Nat.add_assoc]
  exact arithmetic h.fire.1 h.fire.2 l

def operand (m : Nat) : Block := List.replicate m .add

theorem independent (m j : Nat) :
    Legal (operand m) j ∧ value (operand m) j=j+m := by
  induction m generalizing j with
  | zero => exact ⟨trivial,rfl⟩
  | succ m ih =>
    rw [operand,List.replicate_succ,Legal,value,Op.act]
    have r := ih (j+1)
    exact ⟨⟨trivial,r.1⟩,r.2.trans (by omega)⟩

theorem Contact.add (m : Nat) (h : Contact x n b (compile (operand m) s)) :
    Counts (passes x (26+cost (operand m))) (n+rays (operand m)) (m+b.toNat) ∧
    drop (passes x (26+cost (operand m))) (n+rays (operand m))=s := by
  obtain ⟨l,p⟩ := independent m b.toNat
  rw [Nat.add_comm m,←p]
  exact h.consume l

def input (b : Bool) (front : Block) (u : Code) (s : Tape) : Tape :=
  Rec.concat (bits b).testBit 80 (compile front (load u s))

theorem loaded (b : Bool) (front : Block) (u : Code) (s : Tape)
    (l : Legal front b.toNat) :
    Counts (passes (input b front u s) (cost front)) (port front) (value front b.toNat) ∧
    drop (passes (input b front u s) (cost front)) (port front)=load u s := by
  have e : Counts (input b front u s) 80 b.toNat := by
    have w : ∀i<80,input b front u s i=(bits b).testBit i := fun i l => if_pos l
    refine ⟨if b then 1 else 2,(Profile.launch w _).trans ?_⟩
    cases b <;> decide +kernel
  exact arithmetic e (Rec.tail _ _ _) l

theorem period (u : Code) {m : Nat} (h : Repeats s m 372) :
    Repeats (load u s) (span u+2*delay u+m) 372 := by
  induction u with
  | nil => simpa [load,span,delay] using h
  | cons v u ih =>
    have t := compile_period ih v
    rw [load,switch,pack,body,show span (v::u)+2*delay (v::u)+m=
      10+((167+((width v+2*cost v+(span u+2*delay u+m))+2*charge.length))+2*[hot].length) by
        have e : charge.length=26 := by decide +kernel
        simp only [span,rays,delay,ticks,e,List.length_cons,List.length_nil];omega]
    apply joinRepeats
    apply filled
    apply joinRepeats
    exact filled t _

end Restart

end Rule30.Grid.Revisit.Pulse23
