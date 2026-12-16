import Rule30.ForwardLoomBobbinExactResume

/-! A fully active recurrent queue in the ordinary five-rule table.
Reading one body followed by a link writes a link followed by a body.
The split also works for the shortest queue, where the link is born
during the very cycle that consumes it. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Rotor
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)

def front : Tape := [3,4,2,3,4,2,1,3,3,4,1,3,4]
def middle : Tape := [3,4,2,4,2,0,1,4,0,1,3,1,2,1,0,1,0]
def back : Tape := [3,4,2,4,0,3,4,1,2,1,2,3]
def body := children (middle++back)
def link := children front
def seed (n : Nat) := body++copies (link++body) n

theorem parts :
    body.length=125 ∧ link.length=45 ∧
    scan 0 body=⟨0,front++middle⟩ ∧ scan 0 link=⟨0,back⟩ ∧
    (front++middle++back).length=42 ∧
    (front++middle++back).count 3=10 ∧ (front++middle++back).count 4=10 := by
  decide +kernel

theorem joint (u v : Word) (n : Nat) :
    copies (u++v) n++u=u++copies (v++u) n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,copies,List.append_assoc,ih,List.append_assoc,List.append_assoc]

theorem size (n : Nat) : (seed n).length=125+170*n := by
  rw [seed,List.length_append,copies.length,List.length_append,parts.1,parts.2.1]

theorem midway (n : Nat) :
    line source (seed n) 125=link++(copies (body++link) n++children middle) := by
  have e := sweep (x:=body) (y:=copies (link++body) n) (w:=seed n) (t:=0) rfl
  rw [Nat.zero_add,parts.1,show phase 0=0 from rfl,parts.2.2.1] at e
  have f : children (front++middle)=link++children middle := List.flatMap_append
  change _=copies (link++body) n++children (front++middle) at e
  rw [f,←List.append_assoc,joint,List.append_assoc] at e
  exact e

theorem returns (n : Nat) : line source (seed n) 170=seed n := by
  have e := sweep (x:=link) (midway n)
  rw [parts.2.1,show phase 125=0 from rfl,parts.2.2.2.1] at e
  have f : children middle++children back=body := List.flatMap_append.symm
  change _=copies (body++link) n++children middle++children back at e
  rw [List.append_assoc,f,joint] at e
  exact e

theorem repeatAt (n k : Nat) : line source (seed n) (170*k)=seed n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (Exact.after (t:=170*k) (by apply Fin.ext;change (170*k)%5=0;omega)
      ih 170).2.trans (returns n)

theorem periodic (n k t : Nat) :
    phase (170*k+t)=phase t ∧ line source (seed n) (170*k+t)=line source (seed n) t := by
  exact Exact.after (by apply Fin.ext;change (170*k)%5=0;omega) (repeatAt n k) t

theorem survives (n t : Nat) : line source (seed n) t≠[] := by
  intro h
  have e := blank _ _ (169*t) h
  rw [show t+169*t=170*t by omega,repeatAt] at e
  have f := size n
  rw [e,List.length_nil] at f
  omega

theorem trace (n k i : Nat) (h : i<170) :
    tip (line source (seed n) (170*k+i))=(body++link)[i]?.getD false := by
  rw [(periodic n k i).2]
  by_cases l : i<125
  · have a := offset (seed n) body (copies (link++body) n) 0 i rfl (by rw [parts.1];omega)
    rw [Nat.zero_add] at a
    rw [a.2,List.getElem?_append_left (by rw [parts.1];omega)]
  have a := offset _ _ _ _ (i-125) (midway n) (by rw [parts.2.1];omega)
  rw [Nat.add_sub_of_le (by omega : 125≤i)] at a
  rw [a.2,List.getElem?_append_right (by rw [parts.1];omega),parts.1]

def place (r : Digit) : Nat := [80,21,7,3,4][r.val]!

theorem active (n k : Nat) (r : Digit) :
    let t := 170*k+place r
    phase t=r ∧ ∃u,line source (seed n) t=true::u ∧
      line source (seed n) (t+1)=u++birth r := by
  obtain ⟨l,g,h⟩ : place r<170 ∧ phase (place r)=r ∧
      (body++link)[place r]?.getD false=true := by decide +revert
  have e := (periodic n k (place r)).1.trans g
  have a := (trace n k _ l).trans h
  let t := 170*k+place r
  refine ⟨e,?_⟩
  generalize b : line source (seed n) t=w
  rw [show 170*k+place r=t from rfl,b] at a
  cases w with
  | nil => contradiction
  | cons v vs =>
    change v=true at a
    subst v
    refine ⟨vs,rfl,?_⟩
    rw [tick,b,show table source t=birth r from congrArg birth e]
    rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Rotor
