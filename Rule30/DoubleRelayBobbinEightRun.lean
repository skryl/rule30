import Rule30.DoubleRelayBobbinEight

/-! Each arithmetic step takes exactly 16n cyclic tag commands, including
all zeros in the queue. Exhaustion can only occur at a step boundary. -/
namespace Rule30.DoubleRelay.Bobbin.Eight
open ForwardLoom.Bobbin (copies)
open HiddenTile.Ivy.Fifo (Word line config)
open Code (shift emit pass cycle plus)
set_option Elab.async false

def value (s : Table) (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => next s (value s n k)

def clock (s : Table) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => clock s n k+16*value s n k

theorem firstAt (s : Table) (n : Nat) :
    iterateSource CTS.next (start s n) (8*n)=state s 0 (copies W n) := by
  have e := cycle (start s n)
  rw [first,show (start s n).tape.length=8*n from input.length n] at e
  exact e

theorem secondAt (s : Table) (n : Nat) :
    iterateSource CTS.next (start s n) (12*n)=state s (phase n) (choice n) := by
  have e := cycle (state s 0 (copies W n))
  rw [second,show (state s 0 (copies W n)).tape.length=4*n by
    change (copies W n).length=4*n
    rw [copies.length];rfl] at e
  rw [show 12*n=8*n+4*n by omega,plus,firstAt]
  exact e

theorem step (s : Table) (n : Nat) :
    iterateSource CTS.next (start s n) (16*n)=start s (next s n) := by
  have e := cycle (state s (phase n) (choice n))
  rw [third,show (state s (phase n) (choice n)).tape.length=4*n from choice.length n] at e
  rw [show 16*n=12*n+4*n by omega,plus,secondAt]
  exact e

theorem reached (s : Table) (n k : Nat) :
    config (program s) (input n) (clock s n k)=start s (value s n k) := by
  change iterateSource CTS.next (start s n) _=_
  induction k with
  | zero => rfl
  | succ k ih => rw [clock,plus,ih,step,value]

theorem contents (s : Table) (n k : Nat) :
    queue s n (clock s n k)=input (value s n k) := by
  rw [queue,line,reached];rfl

theorem shiftQueue (s : Table) (n k t : Nat) :
    queue s n (clock s n k+t)=queue s (value s n k) t := by
  change (iterateSource CTS.next (start s n) _).tape=_
  rw [plus,show iterateSource CTS.next (start s n) (clock s n k)=_ from reached s n k]
  rfl

theorem after (s : Table) (n t : Nat) :
    queue s n (16*n+t)=queue s (next s n) t := by
  change (iterateSource CTS.next (start s n) _).tape=_
  rw [plus,step];rfl

private theorem remain {p : CTS.Program} (c : CTS.Config p) (t : Nat) (h : t<c.tape.length) :
    (iterateSource CTS.next c t).tape≠[] := by
  induction t generalizing c with
  | zero => exact List.length_pos_iff.mp h
  | succ t ih =>
    apply ih (CTS.next c)
    rw [CTS.next]
    cases e : c.tape with
    | nil => simp [e] at h
    | cons b w =>
      simp only [e,List.length_cons] at h
      cases b <;> simp <;> omega

theorem live (s : Table) (n t : Nat) (h : t<16*n) : queue s n t≠[] := by
  change (iterateSource CTS.next (start s n) t).tape≠[]
  by_cases a : t<8*n
  · exact remain _ _ (by change t<(input n).length;rw [input.length];exact a)
  by_cases b : t<12*n
  · rw [show t=8*n+(t-8*n) by omega,plus,firstAt]
    apply remain
    change t-8*n<(copies W n).length
    rw [copies.length,show W.length=4 from rfl]
    omega
  rw [show t=12*n+(t-12*n) by omega,plus,secondAt]
  apply remain
  change t-12*n<(choice n).length
  rw [choice.length]
  omega

theorem blank (s : Table) (t : Nat) : queue s 0 t=[] := by
  change (iterateSource CTS.next (start s 0) t).tape=[]
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem exhaust (s : Table) (n : Nat) :
    Halts CTS.next CTS.halted (start s n) ↔ ∃k,value s n k=0 := by
  constructor
  · rintro ⟨t,h⟩
    change queue s n t=[] at h
    apply Classical.byContradiction
    intro neg
    have le (k : Nat) : k≤clock s n k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have : value s n k≠0 := fun e => neg ⟨k,e⟩
        rw [clock]
        omega
    have late (k : Nat) : queue s n (t+k)=[] := by
      change (iterateSource CTS.next (start s n) t).tape=[] at h
      change (iterateSource CTS.next (start s n) _).tape=[]
      rw [plus]
      generalize iterateSource CTS.next (start s n) t=c at h ⊢
      induction k with
      | zero => exact h
      | succ k ih => rw [iterateSource,show CTS.next c=c by rw [CTS.next,h]];exact ih
    have e := late (clock s n t-t)
    rw [Nat.add_sub_of_le (le t),contents,input.empty] at e
    exact neg ⟨t,e⟩
  rintro ⟨k,h⟩
  refine ⟨clock s n k,?_⟩
  change queue s n (clock s n k)=[]
  rw [contents,input.empty,h]

end Rule30.DoubleRelay.Bobbin.Eight
