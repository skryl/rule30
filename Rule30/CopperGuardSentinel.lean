import Rule30.CopperGuardForkBlock

/-!
Prefix each source bit by a zero and run one neutral command
before the data command. Every genuine step boundary now either
has an empty tape or has a literal zero at the head.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open CTS (Program Config halted)
open Pulse (Word)
open Siren (after add)
open Queue.Flare.Focus.Path (live state plus successor)

def guard : Word → Word
  | [] => []
  | b::w => false::b::guard w

def program (p : Program) : Program :=
  ⟨2*p.size,by have := p.positive;omega,fun i =>
    if i.val%2=0 then [] else guard (p.rules ⟨i.val/2,by have := i.isLt;omega⟩)⟩

def origin {p : Program} (j : Fin p.size) : Fin (program p).size :=
  ⟨2*j.val,by change _<2*p.size;omega⟩

def active {p : Program} (j : Fin p.size) : Fin (program p).size :=
  ⟨2*j.val+1,by change _<2*p.size;omega⟩

def lift {p : Program} (s : Config p) : Config (program p) :=
  ⟨origin (p:=p) s.phase,guard s.tape⟩

theorem append (u v : Word) : guard (u++v)=guard u++guard v := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,guard,guard,ih];rfl

theorem length (w : Word) : (guard w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [guard,ih,Nat.mul_succ]

theorem done {p : Program} (s : Config p) : halted (lift s) ↔ halted s := by
  change guard s.tape=[] ↔ s.tape=[]
  rw [←List.length_eq_zero_iff,length,←List.length_eq_zero_iff]
  omega

theorem first {p : Program} (j : Fin p.size) (b : Bool) (w : Word) :
    CTS.next (lift (p:=p) ⟨j,b::w⟩)=⟨active (p:=p) j,b::guard w⟩ := by
  simp only [CTS.next,lift,guard,origin,active,Bool.false_eq_true,if_false]
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (active (p:=p) j).isLt

theorem entry {p : Program} (j : Fin p.size) :
    (program p).rules (active (p:=p) j)=guard (p.rules j) := by
  change (if (2*j.val+1)%2=0 then [] else guard (p.rules ⟨(2*j.val+1)/2,_⟩))=_
  rw [if_neg (by omega)]
  apply congrArg guard
  apply congrArg p.rules
  apply Fin.ext
  change (2*j.val+1)/2=j.val
  omega

theorem step {p : Program} (s : Config p) : after (lift s) 2=lift (CTS.next s) := by
  cases s with
  | mk j w =>
    cases w with
    | nil => rfl
    | cons b w =>
      change CTS.next (CTS.next (lift (p:=p) ⟨j,b::w⟩))=_
      rw [first]
      have e : ((active (p:=p) j).val+1)%(program p).size=2*((j.val+1)%p.size) := by
        change (2*j.val+1+1)%(2*p.size)=_
        rw [show 2*j.val+1+1=2*(j.val+1) by omega,Nat.mul_mod_mul_left]
      cases b <;> simp [CTS.next,lift,append,entry,e,origin]

theorem execute (p : Program) (w : Word) (i : Nat) :
    state (program p) (guard w) (2*i)=lift (state p w i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have z : state (program p) (guard w) (2*i+2)=
        after (state (program p) (guard w) (2*i)) 2 := plus _ _ _
    rw [Nat.mul_succ,z,ih,step,successor]

theorem visit (p : Program) (w : Word) (i : Nat) (g : live p w i) :
    live (program p) (guard w) (2*i) := by
  intro k h
  let j := k/2
  have a : ¬halted (state p w j) := g j (by unfold j;omega)
  have r : state (program p) (guard w) k=
      after (state (program p) (guard w) (2*j)) (k-2*j) := by
    conv => lhs;rw [show k=2*j+(k-2*j) by unfold j;omega]
    exact plus _ _ _
  rw [r,execute]
  apply GuardFork.survives
  change k-2*j<(guard (state p w j).tape).length
  rw [length]
  have z : (state p w j).tape.length≠0 := fun e => a (List.length_eq_zero_iff.mp e)
  unfold j at *
  omega

end Rule30.Copper.GuardSentinel
