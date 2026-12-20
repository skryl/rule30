import Rule30.LampStopBorrowCut

/-!
Two interventions on actual generated bits. At any slot boundary a
one-site write chooses whether the suffix decrements. One tick later
the raw difference itself controls the next borrow on a zero digit.
-/
namespace Rule30.LampStop.Borrow.Single
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)

def Ready (x : Row) (j : Int) (g : Bool) (w : List Bool) :=
  Reads x (j-1) 0 (program w) ∧ readAt x (j+1) 0=(false,g)

theorem loaded (j : Int) (x : Row) (g : Bool) (w : List Bool) :
    Ready (load j x g w) j g w :=
  ⟨operands j x (false,g) (program w),ports j x (false,g) (program w)⟩

variable {x : Row} {j : Int} {g q : Bool} {u w : List Bool}

theorem Ready.next (a : Ready x j g (u++w)) :
    Ready (run x (3*u.length)) (j-↑(3*u.length:Nat)) (last g u) w :=
  ⟨remaining a.1,boundary (execute a.1 a.2)⟩

theorem Ready.report (a : Ready x j g w) : Written x j 3 1 g w :=
  Single.report (execute a.1 a.2)

theorem Ready.state (a : Ready x j g w) : x (j+1)=g := by
  simpa [readAt,run] using congrArg Prod.snd a.2

theorem Ready.set (a : Ready x j g w) (b : Bool) :
    put x (j+1) b=load j x b w := by
  have e : x=load j x g w := installed a.1 a.2
  exact (congrArg (fun y => put y (j+1) b) e).trans (replace j x g w b)

theorem Ready.write (a : Ready x j g w) (b : Bool) :
    Ready (put x (j+1) b) j b w := by
  rw [a.set b];exact loaded j x b w

theorem override (j : Int) (x : Row) (g : Bool) (u w : List Bool) (b : Bool) :
    let y := run (load j x g (u++w)) (3*u.length)
    let p := j-↑(3*u.length:Nat)
    y (p+1)=last g u ∧ put y (p+1) b=load p y b w ∧
      Written (put y (p+1) b) p 3 1 b w := by
  have a := (loaded j x g (u++w)).next
  exact ⟨a.state,a.set b,(a.write b).report⟩

def tail (q : Bool) (w : List Bool) : List Digit := (false,q)::(q,q)::program w

def Difference (x : Row) (j : Int) (q b : Bool) (w : List Bool) :=
  Reads x (j-1) 0 (tail q w) ∧ readAt x (j+1) 0=(false,b)

theorem Ready.first (a : Ready x j g (q::w)) :
    Difference (run x 1) (j-1) q (q ^^ g) w := by
  constructor
  · exact remainder (u:=[(q,q)]) (v:=tail q w) a.1
  · rw [show j-1+1=j+1-↑(1:Nat) by omega,later,localStep,a.2]
    have e : readAt x (j-1) 0=(q,q) := a.1 0 (by simp [program])
    rw [e];exact (Single.step g q).1

variable {e : Bool}

theorem Difference.state (a : Difference x j q e w) : x (j+1)=e := by
  simpa [readAt,run] using congrArg Prod.snd a.2

theorem Difference.write (a : Difference x j q e w) (b : Bool) :
    Difference (put x (j+1) b) j q b w := by
  have f : put x (j+1) b=setup j x (false,b) (tail q w) := by
    refine (congrArg (fun y => put y (j+1) b) (installed a.1 a.2)).trans ?_
    funext i
    by_cases h : i=j+1
    · subst i;simp [put,setup,show ¬j+1<j by omega,show j+1≠j by omega]
    simp [put,setup,h]
  rw [f]
  exact ⟨operands j x (false,b) (tail q w),ports j x (false,b) (tail q w)⟩

theorem Difference.after (a : Difference x j q e w) :
    readAt x (j+1) 1=(q,q ^^ e) ∧ Ready (run x 2) (j-2) (carry e q) w := by
  have left : readAt x (j-1) 0=(false,q) := a.1 0 (by simp [tail])
  have right : readAt x (j-1) 1=(q,q) := a.1 1 (by simp [tail])
  have m : readAt x (j+1) 1=(q,q ^^ e) := by
    rw [localStep x j 0,left,a.2]
    cases q <;> cases e <;> rfl
  refine ⟨m,remainder (u:=[(false,q),(q,q)]) (v:=program w) a.1,?_⟩
  rw [show j-2+1=j+1-↑(2:Nat) by omega,later,Nat.add_zero,
    localStep x j 1,right,m]
  cases q <;> cases e <;> rfl

/-- An intervention at the difference, one tick before it is consumed.
The next pair exposes the reread, then the rest of the operation
executes with the resulting borrow. -/
theorem reread (j : Int) (x : Row) (g : Bool) (u w : List Bool) (q b : Bool) :
    let y := run (load j x g (u++q::w)) (3*u.length+1)
    let p := j-↑(3*u.length:Nat)
    let z := put y p b
    y p=(q ^^ last g u) ∧ readAt z p 1=(q,q ^^ b) ∧
      Ready (run z 2) (p-3) (carry b q) w := by
  dsimp only
  rw [run_add]
  have a := (loaded j x g (u++q::w)).next.first
  have h := (a.write b).after
  have s := a.state
  rw [Int.sub_add_cancel] at h s
  exact ⟨s,h.1,by rw [show j-↑(3*u.length:Nat)-3=j-↑(3*u.length:Nat)-1-2 by omega];exact h.2⟩

end Rule30.LampStop.Borrow.Single
