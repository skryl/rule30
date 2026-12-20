import Rule30.BobbinLogicTailRenew


/-! Every positive normalized section of at most five highs shrinks
on one of the two base-25 inputs, even for different choices of wait.
The numerical sweep evaluator is proved correct before it is used to
check the finite cases in the kernel. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew
open Action (below)
open Ages.Fold (image SendsTo)
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

def raw (w : Tape) := w.map Fin.val

def push (p : Nat) : List Nat → List Nat
  | [] => []
  | a::x =>
    if a==3 then push ((p+1)%5) x
    else if a==4 then (p+2)%5::(p+3)%5::push p x
    else (p+(if a==0 then 0 else if a==1 then 2 else 1))%5::push p x

theorem push_ok (p : Digit) (w : Tape) : push p.val (raw w) = raw (send p w).ones := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [send.cons]
    change push p.val (a.val :: raw w) = raw (put p a ++ (send (Fifo.next p a) w).ones)
    simp only [raw,List.map_append]
    rw [←raw,←raw,←raw,←ih,push]
    have f : ∀i:Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
    rcases f a with rfl|rfl|rfl|rfl|rfl <;> rcases f p with rfl|rfl|rfl|rfl|rfl <;> rfl

def loop : List Nat → List Nat → List Nat
  | [],x => x
  | _::_,[] => []
  | p::s,x => loop s (push p x)

def stage (b : Bool) (w : Tape) := loop (raw (fixed b)) (raw (Normal.move (first b) w))

theorem loop_ok (s w : Tape) : loop (raw s) (raw w)=raw (below w s) := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih =>
    cases w with
    | nil =>
      have a : below [] s=[] := by
        clear ih
        induction s with
        | nil => rfl
        | cons q s ih => exact ih
      rw [below,send.nil]
      change []=raw (below [] s)
      rw [a];rfl
    | cons i w =>
      change loop (raw s) (push p.val (raw (i::w)))=_
      rw [push_ok,ih,below]

theorem decode (b : Bool) (w : Tape) : stage b w=raw (core b w) := loop_ok _ _

theorem recover {u v : Tape} (e : raw u=raw v) : u=v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons a v => contradiction
  | cons i u ih =>
    cases v with
    | nil => contradiction
    | cons j v =>
      change i.val::raw u=j.val::raw v at e
      rw [Fin.ext (List.cons.inj e).1, ih (List.cons.inj e).2]

theorem four : ∀a b c d,stage true [a,b,c,d]=[] := by
  decide +kernel

def accept (w : Tape) :=
  stage true w=[] ∨ stage false w=[] ∨ stage false w=raw short

instance (w : Tape) : Decidable (accept w) := by unfold accept;infer_instance

private theorem five0 : ∀b c d e,accept [0,b,c,d,e] := by
  decide +kernel

private theorem five1 : ∀b c d e,accept [1,b,c,d,e] := by
  decide +kernel

private theorem five2 : ∀b c d e,accept [2,b,c,d,e] := by
  decide +kernel

private theorem five3 : ∀b c d e,accept [3,b,c,d,e] := by
  decide +kernel

private theorem five4 : ∀b c d e,accept [4,b,c,d,e] := by
  decide +kernel


theorem five (a b c d e : Digit) : accept [a,b,c,d,e] := by
  have f : ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases f a with rfl|rfl|rfl|rfl|rfl
  · exact five0 b c d e
  · exact five1 b c d e
  · exact five2 b c d e
  · exact five3 b c d e
  exact five4 b c d e

theorem erased {w : Tape} (h : w.length≤4) : core true w=[] := by
  have z (y : Tape) (l : y.length=4) : core true y=[] := by
    apply recover
    rw [←decode]
    match y with
    | [a,b,c,d] => exact four a b c d
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l
  have p := z (w++List.replicate (4-w.length) 0) (by
    simp only [List.length_append,List.length_replicate]
    omega)
  rw [core,Normal.move,List.map_append,Action.below.product,List.append_eq_nil_iff] at p
  exact p.1

theorem shrinks {w : Tape} (h : 0<w.length) (l : w.length≤5) (q : Bool → Nat) :
    ∃b,(finish b (q b) w).length<w.length := by
  have zero (b : Bool) (e : core b w=[]) : (finish b (q b) w).length<w.length := by
    rw [finish,e,Action.below.append,quiet [] (.inl rfl)]
    exact h
  by_cases a : w.length≤4
  · exact ⟨true,zero _ (erased a)⟩
  have s : accept w := by
    have p : w.length=5 := by omega
    match w with
    | [a,b,c,d,e] => exact five a b c d e
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at p
  rw [accept,decode,decode] at s
  rcases s with y|y|y
  · exact ⟨true,zero _ (recover (v:=[]) y)⟩
  · exact ⟨false,zero _ (recover (v:=[]) y)⟩
  refine ⟨false,?_⟩
  have j := recover y
  rw [finish,j,Action.below.append,quiet short (.inr rfl)]
  exact Nat.lt_of_not_ge a

theorem minimum {c : Tape} (q : Bool → Nat) (e s t : Bool → Tape)
    (h : 0<(image c).length)
    (u : ∀b,SendsTo (Base25.Switch.output (some b) (q b)) c (e b) (s b++c++t b)) :
    6≤(image c).length := by
  apply Classical.byContradiction
  intro z
  obtain ⟨b,j⟩ := shrinks h (by omega) q
  exact Nat.not_lt_of_ge (bound (necessary (u b))) j

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew
