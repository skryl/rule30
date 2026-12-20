import Rule30.BobbinLogicReturnNormalTwo

/-! An arbitrarily long binary string of five-letter records.
The two outside runs may be any lengths. Every such normalized
controller excludes the uniform countdown, wherever the register
is inserted into the original word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
open Stack.Countdown (Counts)
open Energy (mass)
open Branch (sec)
set_option Elab.async false

def run (d : Digit) (n : Nat) := List.replicate n d

theorem merge (d : Digit) (n m : Nat) : run d n++run d m=run d (n+m) := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add,run,List.replicate_succ,←run,List.cons_append,ih]
    exact (List.replicate_succ ..).symm

def blocks (i j : Digit) (bs : List Bool) :=
  bs.flatMap (fun b => run (if b then i else j) 5)

def bank (i j : Digit) (bs : List Bool) (m n : Nat) :=
  run i m++(blocks i j bs++run j n)

theorem shiftBank (p i j : Digit) (bs : List Bool) (m n : Nat) :
    move p (bank i j bs m n)=bank (p+i) (p+j) bs m n := by
  have e : move p (blocks i j bs)=blocks (p+i) (p+j) bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change move p (run (if b then i else j) 5++blocks i j bs)=
        run (if b then p+i else p+j) 5++blocks (p+i) (p+j) bs
      rw [move,List.map_append,←move,←move,ih]
      cases b <;> rfl
  unfold bank
  simp only [move,List.map_append] at e ⊢
  rw [e]
  simp [run]

theorem mark (p : Digit) (n : Nat) : send p (run 3 n)=⟨p+phase n,[]⟩ := by
  induction n generalizing p with
  | zero => rw [show p+phase 0=p by decide +revert];rfl
  | succ n ih =>
    rw [run,List.replicate_succ,←run,send.cons,phase.add]
    change send (p+1) (run 3 n)=_
    rw [ih,(show ∀x y : Digit,x+1+y=x+(y+1) by decide)]

theorem write {d : Digit} (p : Digit) (n : Nat) (h : d.val<3) :
    send p (run d n)=⟨p,run ((put p d).headD 0) n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := (show ∀i r : Digit,r.val<3 →
        next i r=i ∧ put i r=[(put i r).headD 0] by decide) p d h
    rw [run,List.replicate_succ,←run,send.cons,g.1,ih,g.2]
    rfl

theorem records {i j d : Digit} (p : Digit) (bs : List Bool)
    (v : d.val<3) (a : i=3 ∨ i=d) (b : j=3 ∨ j=d) :
    ∃k,send p (blocks i j bs)=⟨p,run ((put p d).headD 0) k⟩ := by
  induction bs with
  | nil => exact ⟨0,rfl⟩
  | cons bit bs ih =>
    obtain ⟨k,h⟩ := ih
    change ∃_,send p (run (if bit then i else j) 5++blocks i j bs)=_
    rw [send.append]
    have c : (if bit then i else j)=3 ∨ (if bit then i else j)=d :=
      by cases bit;exact b;exact a
    rcases c with c|c
    · rw [c,mark,(show ∀x : Digit,x+phase 5=x by decide) p]
      exact ⟨k,h⟩
    rw [c,write _ _ v,h]
    refine ⟨5+k,?_⟩
    simp only [pre,merge]

theorem left {d : Digit} (bs : List Bool) (m n : Nat) (v : d.val<3) :
    Clear (sec (bank 3 d bs m n) 0) := by
  obtain ⟨k,h⟩ := records (i:=3) (j:=d) (0+phase m) bs v (Or.inl rfl) (Or.inr rfl)
  rw [sec,bank,send.append,mark,send.append,h,write _ _ v]
  simp only [pre,List.nil_append,merge]
  exact pure ..

theorem right {d : Digit} (bs : List Bool) (m n : Nat) (v : d.val<3) :
    Clear (sec (bank d 3 bs m n) 0) := by
  obtain ⟨k,h⟩ := records (i:=d) (j:=3) 0 bs v (Or.inr rfl) (Or.inl rfl)
  rw [sec,bank,send.append,write _ _ v,send.append,h,mark]
  simp only [pre,List.append_nil,merge]
  exact pure ..

def Apart (i j : Digit) := j=i+2 ∨ i=j+2

theorem boundedBank {a : Tape} {i j : Digit} (bs : List Bool) (m n : Nat)
    (d : Apart i j) (e : sec a 0=bank i j bs m n) : Bounded a := by
  have z := (show ∀i j : Digit,Apart i j →
      3-i≠3-j ∧ (3-i+j).val<3 ∧ (3-j+i).val<3 by unfold Apart;decide) i j d
  apply pair z.1
  · rw [uniform a,e,shiftBank,(show ∀x : Digit,3-x+x=3 by decide)]
    exact left bs m n z.2.1
  rw [uniform a,e,shiftBank,(show ∀x : Digit,3-x+x=3 by decide)]
  exact right bs m n z.2.2

theorem blockedBank {l r : Tape} {i j : Digit} (bs : List Bool) (m n : Nat)
    (d : Apart i j) (e : sec (l++r) 0=bank i j bs m n) (q : Digit)
    (u : Tape) (p : 0<mass u) (h : Nat) : ¬Counts ⟨q,l,u,r⟩ h :=
  allCuts (boundedBank bs m n d e) rfl q u p h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
