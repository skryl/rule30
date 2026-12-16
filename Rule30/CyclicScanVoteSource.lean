import Rule30.CyclicScanVoteGate
import Rule30.CyclicScanSource

/-! Literal cyclic tag program (empty, 10000, 10000, 1, 1).
The two independent leading slots shift the generated blocks into
an erasing phase or a self-regenerating phase. Two occupied slots
also create an extra block, so all three voters can affect halting. -/
namespace Rule30.CyclicScan.Vote

set_option Elab.async false

namespace Source

abbrev Word := List Bool
def block : Word := [true,false,false,false,false]
def rule (i : Fin 5) : Word := if i.val=0 then [] else if i.val≤2 then block else [true]
def program : CTS.Program := ⟨5,by decide,rule⟩
abbrev State := CTS.Config program
def state (p : Fin 5) (w : Word) : State := ⟨p,w⟩
abbrev move (c : State) (n : Nat) := iterateSource CTS.next c n
abbrev Stops (c : State) := Halts CTS.next CTS.halted c

def digit (d : Bool) : Word := [false,d,false,false,false]
def input (a b : Bool) (w : Word) := false::false::false::a::b::w.flatMap digit
def first (a : Bool) : Word := if a then [true] else []
def payload : Nat → Word
  | 0 => []
  | n+1 => block++payload n
def queued (a b : Bool) (w : Word) := first a++first b++payload (w.count true)
abbrev start (a b : Bool) (w : Word) := CTS.initial program (input a b w)

theorem add (c : State) (n m : Nat) :
    move c (n+m)=move (move c n) m := by
  induction n generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add];exact ih (CTS.next c)

theorem payload.append (n : Nat) : payload n++block=payload (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [payload,List.append_assoc,ih];rfl

theorem fields (a b : Bool) (v : Word) :
    move (state 0 (false::false::false::a::b::v)) 5=state 0 (v++(first a++first b)) := by
  cases a <;> cases b <;> simp [move,iterateSource,state,CTS.next,program,rule,first,
    List.append_assoc] <;> first | exact ⟨rfl,rfl⟩ | rfl

theorem data (w v : Word) :
    move (state 0 (w.flatMap digit++v)) (5*w.length)=state 0 (v++payload (w.count true)) := by
  induction w generalizing v with
  | nil => simp [move,iterateSource,payload]
  | cons d w ih =>
    rw [List.length_cons,show 5*(w.length+1)=5+5*w.length by omega,add,
      List.flatMap_cons,List.append_assoc,List.count_cons]
    have k : move (state 0 (digit d++(w.flatMap digit++v))) 5=
        state 0 (w.flatMap digit++(v++if d then block else [])) := by
      cases d <;> simp [move,iterateSource,digit,state,CTS.next,program,rule,List.append_assoc]
        <;> decide +kernel
    rw [k,ih]
    cases d <;> simp [payload,List.append_assoc]

theorem pass (a b : Bool) (w : Word) :
    move (start a b w) (5+5*w.length)=state 0 (queued a b w) := by
  change move (state 0 (false::false::false::a::b::w.flatMap digit)) _=_
  rw [add,fields,data];rfl

theorem inputLength (a b : Bool) (w : Word) : (input a b w).length=5+5*w.length := by
  have h : (w.flatMap digit).length=5*w.length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 5+_=_
      omega
  simp only [input,List.length_cons,h];omega

theorem blockStep (p : Fin 5) (v : Word) :
    move (state p (block++v)) 5=state p (v++rule p) := by
  have k : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
  rcases k with rfl|rfl|rfl|rfl|rfl <;>
    simp [move,iterateSource,block,state,CTS.next,program,rule,List.append_assoc] <;>
    rfl

theorem drain (n : Nat) : move (state 0 (payload n)) (5*n)=state 0 [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 5*(n+1)=5+5*n by omega,payload,add,blockStep,
      show rule 0=[] by rfl,List.append_nil,ih]

theorem pump (p : Fin 5) (n : Nat) (q : p=1 ∨ p=2) :
    move (state p (payload (n+1))) 5=state p (payload (n+1)) := by
  rw [payload,blockStep,show rule p=block by rcases q with rfl|rfl <;> rfl,
    payload.append]
  rfl

theorem absorb {c : State} (h : CTS.halted c) (n : Nat) : move c n=c := by
  have q : CTS.next c=c := by rw [CTS.next,show c.tape=[] from h]
  induction n with
  | zero => rfl
  | succ n ih => change move (CTS.next c) n=c;rw [q,ih]

theorem shift (c : State) (n : Nat) : Stops c ↔ Stops (move c n) := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    change CTS.halted (move (move c n) m)
    rw [←add,Nat.add_comm,add,absorb h];exact h
  rintro ⟨m,h⟩
  refine ⟨n+m,?_⟩
  change CTS.halted (move c (n+m));rw [add];exact h

theorem forever (p : Fin 5) (n : Nat) (q : p=1 ∨ p=2) :
    Stops (state p (payload n)) ↔ n=0 := by
  cases n with
  | zero => exact iff_of_true ⟨0,rfl⟩ rfl
  | succ n =>
    refine iff_of_false ?_ (by omega)
    rintro ⟨m,h⟩
    let c := state p (payload (n+1))
    have f (i : Nat) : move c (5*i)=c := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.mul_succ,add,ih];exact pump p n q
    have g := absorb (c:=move c m) h (5*m-m)
    rw [←add,Nat.add_sub_of_le (by omega),f] at g
    have d : c.tape=[] := g.symm ▸ (show (move c m).tape=[] from h)
    contradiction

theorem stops (a b : Bool) (w : Word) :
    Stops (start a b w) ↔ majority a b (decide (0<w.count true))=false := by
  rw [shift _ (5+5*w.length),pass]
  cases a <;> cases b
  · exact iff_of_true ⟨5*w.count true,by
      change CTS.halted (move (state 0 (payload (w.count true))) _)
      rw [drain];rfl⟩ rfl
  · rw [shift _ 1,show move (state 0 (queued false true w)) 1=
      state 1 (payload (w.count true)) by
        simp [move,iterateSource,queued,first,state,CTS.next,program,rule],forever _ _ (Or.inl rfl)]
    simp only [majority,Bool.false_and,Bool.true_and,Bool.false_or,decide_eq_false_iff_not,
      Nat.not_lt,Nat.le_zero]
  · rw [shift _ 1,show move (state 0 (queued true false w)) 1=
      state 1 (payload (w.count true)) by
        simp [move,iterateSource,queued,first,state,CTS.next,program,rule],forever _ _ (Or.inl rfl)]
    simp only [majority,Bool.false_and,Bool.true_and,Bool.false_or,Bool.or_false,
      decide_eq_false_iff_not,Nat.not_lt,Nat.le_zero]
  rw [shift _ 2,show move (state 0 (queued true true w)) 2=
    state 2 (payload (w.count true)++block) by
      simp [move,iterateSource,queued,first,state,CTS.next,program,rule],payload.append,forever _ _ (Or.inr rfl)]
  simp [majority]

end Source

end Rule30.CyclicScan.Vote
