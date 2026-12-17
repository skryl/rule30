import Rule30.BobbinLogicQuotientStages

/-! A remainder controls the write phase of five literal data banks.
Exactly one bank passes its own count to the cursor on the next sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open Action (act below rep)
open Drift (Sends flat)
open Reel (ticks)
set_option Elab.async false

abbrev Words := Digit → Nat

def sectionAt (b : Tape) (n : Nat) := ticks 1 n ++ b

def banks (b : Tape) (f : Words) :=
  sectionAt b (f 0) ++ sectionAt b (f 1) ++ sectionAt b (f 2) ++
  sectionAt b (f 3) ++ sectionAt b (f 4)

def row (q : Digit) (f : Words) :=
  ticks (q+2) (f 0) ++ ticks (q+3) (f 1) ++ ticks (q+4) (f 2) ++
  ticks q (f 3) ++ ticks (q+1) (f 4)

theorem ones (q : Digit) (n : Nat) : send q (ticks 1 n) = ⟨q,ticks (q+2) n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change send q (1::ticks 1 n)=_
    rw [send.cons,show next q 1=q by rfl,ih]
    rfl

theorem part (q : Digit) (m : Nat) :
    send q (sectionAt [3] m)=⟨q+1,ticks (q+2) m⟩ := by
  rw [sectionAt,send.append,ones]
  change pre (ticks (q+2) m) ⟨q+1,[]⟩=_
  rw [pre,List.append_nil]

theorem print (q : Digit) (f : Words) : send q (banks [3] f)=⟨q,row q f⟩ := by
  rw [banks,send.append,send.append,send.append,send.append,part,part,part,part,part]
  simp only [pre,row,List.append_assoc]
  have a (x : Digit) : x+1+1+1+1+1=x := by decide +revert
  have b (x : Digit) : x+1+2=x+3 := by decide +revert
  have c (x : Digit) : x+1+1+2=x+4 := by decide +revert
  have d (x : Digit) : x+1+1+1+2=x := by decide +revert
  have e (x : Digit) : x+1+1+1+1+2=x+1 := by decide +revert
  rw [a,e,d,c,b]

def adjust (p d x : Digit) := if d=3 then p+x else p

theorem passage (p d : Digit) (n : Nat) :
    (send p (ticks d n)).write=adjust p d (phase n) := by
  by_cases h : d=3
  · subst d
    have e : ticks 3 n = Drift.shifts n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [ticks,rep,←ticks,ih,Drift.shifts,Drift.shifts,List.replicate_succ];rfl
    rw [e,Drift.moved,adjust,if_pos rfl]
  rw [adjust,if_neg h]
  induction n with
  | zero => rfl
  | succ n ih =>
    change (send p (d::ticks d n)).write=_
    rw [send.cons]
    change (send (next p d) (ticks d n)).write=_
    rw [next,if_neg h,ih]

theorem selected (p q : Digit) (f : Words) :
    (send p (row q f)).write=p+phase (f (1-q)) := by
  have h (c : Digit) (u v : Tape) :
      (send c (u++v)).write=(send (send c u).write v).write := by
    rw [send.append];rfl
  rw [row,h,h,h,h,passage,passage,passage,passage,passage]
  have e : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by decide +revert
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
