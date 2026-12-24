import Rule30.BobbinLogicReturnCyclerTwinPulseRepeat

/-! Equal released banks force the same remaining sequence of
counts. The growth branch also retains the age of the register. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
open Action (rep)
open HiddenTile.Ivy.Fifo (Word)
open Reel (ticks)
set_option Elab.async false

theorem delayUnique {v w : Word} (e : delay v=delay w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> contradiction
  | cons b v ih =>
    cases w with
    | nil => cases b <;> contradiction
    | cons a w =>
      rw [delay,delay,List.flatMap_cons,List.flatMap_cons] at e
      by_cases h : b=a
      · subst a
        rw [List.append_cancel_left_eq] at e
        rw [ih e]
      cases b <;> cases a <;> simp [packet] at e h

def lastCount (w : Word) := (w.reverse.takeWhile id).length

theorem endCount (w : Word) (n : Nat) :
    lastCount (w ++ [false] ++ votes n)=n := by
  induction n with
  | zero => simp [lastCount,votes]
  | succ n ih =>
    rw [show votes (n+1)=votes n++[true] from List.replicate_append_replicate.symm,
      ←List.append_assoc,lastCount,List.reverse_append]
    change (true::((w++[false]++votes n).reverse.takeWhile id)).length=_
    rw [List.length_cons]
    exact congrArg Nat.succ ih

theorem endQueue (n : Nat) (ns : List Nat) :
    queue (n::ns)=delay (delay (queue ns)) ++ [false,false,false,false,false] ++ votes n := by
  rw [queue,delay,List.flatMap_append]
  rfl

theorem top (n : Nat) (ns : List Nat) : lastCount (queue (n::ns))=n := by
  rw [endQueue,show [false,false,false,false,false]=[false,false,false,false]++[false] by rfl,
      ←List.append_assoc,endCount]

theorem full (n : Nat) (ns : List Nat) : queue (n::ns)≠[] := by
  simp [endQueue]

theorem queueUnique {xs ys : List Nat} (h : queue xs=queue ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons n ys => exact (full n ys h.symm).elim
  | cons n xs ih =>
    cases ys with
    | nil => exact (full n xs h).elim
    | cons m ys =>
      have e := congrArg lastCount h
      rw [top,top] at e
      subst m
      rw [endQueue,endQueue,List.append_cancel_right_eq,List.append_cancel_right_eq] at h
      rw [ih (delayUnique (delayUnique h))]

def reverseCode (b : Bool) (j : Nat) (x : Bool) := (code b j x).reverse

theorem flip (b : Bool) (j : Nat) (w : Word) :
    (w.flatMap (code b j)).reverse=w.reverse.flatMap (reverseCode b j) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons,List.reverse_append,List.reverse_cons,List.flatMap_append,ih]
    simp [reverseCode]

theorem reverseUnique (b : Bool) (j : Nat) {v w : Word}
    (e : v.flatMap (reverseCode b j)=w.flatMap (reverseCode b j)) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons x w => cases b <;> cases x <;> simp [reverseCode,code,mark] at e
  | cons x v ih =>
    cases w with
    | nil => cases b <;> cases x <;> simp [reverseCode,code,mark] at e
    | cons y w =>
      rw [List.flatMap_cons,List.flatMap_cons] at e
      by_cases h : x=y
      · subst y
        rw [List.append_cancel_left_eq] at e
        rw [ih e]
      cases b <;> cases x <;> cases y <;> simp [reverseCode,code,mark] at e h

theorem codeUnique (b : Bool) (j : Nat) {v w : Word}
    (e : v.flatMap (code b j)=w.flatMap (code b j)) : v=w := by
  have h := congrArg List.reverse e
  rw [flip,flip] at h
  exact List.reverse_inj.mp (reverseUnique b j h)

def beacon (b : Bool) : Digit := if b then 0 else 1

theorem sizeMark (j : Nat) (d : Digit) :
    (mark j d).count 0=if d=0 then 1 else 0 := by
  simp [mark,tickMap,List.count_replicate]
  exact (show ∀x : Digit, List.count 0 [x]=if x=0 then 1 else 0 by decide) d

theorem tally (b : Bool) (j y : Nat) (w : Word) :
    (row b j y w).count (beacon b)=y+1 := by
  have h : (w.flatMap (code b j)).count (beacon b)=0 := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.flatMap_cons,List.count_append,ih]
      cases b <;> cases x <;> simp [code,beacon,sizeMark]
  have m : (block b j).count (beacon b)=1 := by
    cases b <;> simp [block,beacon,sizeMark]
  rw [row,List.count_append,h,Nat.add_zero]
  generalize y+1=n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,List.count_append,m,ih,Nat.add_comm]

def age (w : Tape) := (w.takeWhile (· == 1)).length

theorem elapsed (j y : Nat) (w : Word) : age (row true j y w)=j := by
  have h (v : Tape) (n : Nat) : age (mark n 0 ++ v)=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((1::(mark n 0 ++ v)).takeWhile (· == 1)).length=_
      exact congrArg Nat.succ ih
  rw [row,rep,List.append_assoc]
  exact h _ _

theorem retains (b : Bool) {j k y z : Nat} {xs ys : List Nat}
    (e : row b j y (queue xs)=row b k z (queue ys)) :
    y=z ∧ xs=ys ∧ (b=true → j=k) := by
  have h := congrArg (List.count (beacon b)) e
  rw [tally,tally] at h
  have u : y=z := by omega
  subst z
  have a : b=true → j=k := by
    intro g
    subst b
    have v := congrArg age e
    rwa [elapsed,elapsed] at v
  have f : row b k y (queue ys)=row b j y (queue ys) := by
    cases b
    · rfl
    rw [a rfl]
  rw [f,row,row,List.append_cancel_left_eq] at e
  exact ⟨rfl,queueUnique (codeUnique b j e),a⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
