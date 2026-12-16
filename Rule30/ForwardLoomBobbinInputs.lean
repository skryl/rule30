import Rule30.ForwardLoomBobbinSelector

/-! Independent input positions. A true input applies opposite
translations at two consecutive coordinates. Later positions are
installed first so that each control prefix is still binary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word)

def chain (p : Digit) : Word → Tape
  | [] => [p]
  | b::bs => (p+value b)::(digits bs++[0])

theorem chain.length (p : Digit) (xs : Word) :
    (chain p xs).length=xs.length+1 := by
  cases xs <;> simp [chain,digits]

theorem chain.zero (xs : Word) :
    chain 0 xs=digits xs++[0] := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x <;> rfl

theorem chain.head (xs : Word) :
    ∃p ys,digits xs++[0]=p::ys ∧ ys.length=xs.length ∧
      ∀v,chain v xs=(v+p)::ys := by
  cases xs with
  | nil =>
    exact ⟨0,[],rfl,rfl,fun v=>congrArg (fun p=>[p])
      ((show ∀j : Digit,j=j+0 by decide) v)⟩
  | cons x xs =>
    exact ⟨value x,digits xs++[0],rfl,by simp [digits],fun _=>rfl⟩

def pulse (i k : Nat) :=
  controlled (i+1) k (fun _=>4)++controlled i (k+1) (fun _=>1)

def block (i k : Nat) (x : Bool) : Tape := if x then pulse i k else []

theorem applyBlock (z : Word) (b x : Bool) (p : Digit) (ys : Tape) (i k : Nat)
    (l : z.length=i) (m : ys.length=k) :
    act (block i k x) (digits z++value b::(value x+p)::ys)=
      digits z++(value b+value x)::p::ys := by
  cases x
  · have t : ∀p : Digit,0+p=p ∧ p+0=p := by decide
    rw [block,if_neg (by decide),none,show value false=0 from rfl,(t p).1,(t _).2]
  have f : ∀p : Digit,1+p+4=p := by decide
  rw [block,if_pos rfl,pulse,append,
    show digits z++value b::(value true+p)::ys=
      digits (z++[b])++(value true+p)::ys by rw [digits.join,List.append_assoc];rfl,
    controlled.run _ _ _ (z++[b]) _ _ (by simp [l]) m,digits.join,List.append_assoc]
  change act (controlled i (k+1) (fun _=>1)) (digits z++value b::(1+p+4)::ys)=_
  rw [f,controlled.run _ _ _ _ _ _ l (by simp [m])]
  rfl

def inputs (i k : Nat) : Word → Tape
  | [] => []
  | x::xs => inputs (i+1) k xs ++ block i (xs.length+k) x

theorem loadBits (z : Word) (b : Bool) (xs : Word) (ys : Tape)
    (i k : Nat) (l : z.length=i) (m : ys.length=k) :
    act (inputs i k xs) (digits z++value b::(digits xs++ys))=
      digits z++(chain (value b) xs++ys) := by
  induction xs generalizing i z b with
  | nil => rw [inputs,none];rfl
  | cons x xs ih =>
    have f := ih (z++[b]) x (i+1) (by simp [l])
    rw [digits.join,List.append_assoc,List.append_assoc] at f
    obtain ⟨p,y,e,d,g⟩ := chain.head xs
    have t : digits (x::xs)=value x::digits xs := rfl
    rw [inputs,append,t,List.cons_append]
    change act _ (digits z++value b::value x::(digits xs++ys))=digits z++value b::(chain (value x) xs++ys) at f
    rw [f,g,List.cons_append]
    change act _ (digits z++value b::(value x+p)::(y++ys))=_
    rw [applyBlock _ _ _ _ _ _ _ l (by simp [d,m]),chain,e,List.cons_append,List.cons_append]

theorem loaded (xs : Word) (ys : Tape) (k : Nat) (m : ys.length=k) :
    act (inputs 0 k xs) (0::(digits xs++ys))=digits xs++(0::ys) := by
  have h := loadBits [] false xs ys 0 k rfl m
  rw [show value false=0 from rfl,chain.zero,List.append_assoc] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Action
