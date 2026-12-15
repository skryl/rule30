import Rule30.TagRelayLoop

/-! The head of each two-digit queue is supplied by the preceding
append. The same rule accepts the generated 1 and rejects the
generated 0. Flipping either one leaves a valid source orbit. -/
namespace Rule30.TagRelay.Loop

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (tape)
open HiddenTile.Ivy.Fifo (table takeOne line)

def schedule : CTS.Program :=
  ⟨7,by decide,fun i => [[true,true],[true],[],[false,true],[true],[false,true],[]][i.val]!⟩

def code := Queue.feed schedule
def live (k : Nat) : Value := [0,2,2,0,6,0,6][k%7]!
def exit (n : Nat) (b : Bool) := 7*n+(if b then 1 else 4)
def beginTurn (n : Nat) (b : Bool) := exit n b+1
def lag (b : Bool) := if b then 1 else 5
def empty (n : Nat) (b : Bool) := beginTurn n b+lag b
def states (b : Bool) (j : Nat) : Value :=
  (if b then [0] else [2,1,6,0,0])[j]?.getD 4

variable {x : Row} {n k j : Nat} {b : Bool}

theorem repeats : Repeats code 0 7 := Queue.cyclic schedule

theorem tableAt (k : Nat) : table schedule k=table schedule (k%7) := by
  apply congrArg schedule.rules
  apply Fin.ext
  change k%7=(k%7)%7
  omega

theorem turn (k : Nat) :
    takeOne (table schedule k) (tape (live k))=tape (live (k+1)) := by
  have f : ∀i : Fin 7,takeOne (table schedule i.val) (tape (live i.val))=
      tape (live (i.val+1)) := by decide +kernel
  have g := f ⟨k%7,by omega⟩
  rw [tableAt k]
  simpa only [live,Nat.mod_mod,show (k%7+1)%7=(k+1)%7 by omega] using g

theorem loop (k : Nat) : line schedule [true] k=tape (live k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Ivy.Fifo.tick,ih,turn]

theorem fits : Queue.Fits schedule [true] := by
  intro k
  rw [loop,Queue.fits,Queue.tape.round]

theorem running (k : Nat) : line schedule [true] k≠[] := by
  rw [loop,live]
  exact (by decide : ∀i : Fin 7,tape [0,2,2,0,6,0,6][i.val]!≠[]) ⟨k%7,by omega⟩

theorem span (n : Nat) (b : Bool) :
    live (exit n b-1)=0 ∧ live (exit n b)=pair b ∧ live (beginTurn n b)=(if b then 2 else 0) ∧
    table schedule (exit n b-1)=[b,true] ∧ table schedule (exit n b)=[true] := by
  rw [tableAt (exit n b-1),tableAt (exit n b)]
  unfold beginTurn exit live
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,
    show (7*n+4-1)%7=3 by omega,show (7*n+4)%7=4 by omega,
    show (7*n+4+1)%7=5 by omega,show (7*n+1-1)%7=0 by omega,
    show (7*n+1)%7=1 by omega,show (7*n+1+1)%7=2 by omega] <;> decide

theorem donor (n : Nat) (b : Bool) :
    line schedule [true] (exit n b-1)=[true] ∧
    table schedule (exit n b-1)=[b,true] ∧
    line schedule [true] (exit n b)=[b,true] ∧ table schedule (exit n b)=[true] := by
  obtain ⟨s,v,_,a,c⟩ := span n b
  rw [loop,loop,s,v]
  exact ⟨rfl,a,by cases b <;> rfl,c⟩

theorem put (n : Nat) (b c : Bool) : code (exit n b) (pair c)=if c then 2 else 0 := by
  rw [code,Queue.feed,(span n b).2.2.2.2]
  cases c <;> rfl

theorem enter (n : Nat) (b : Bool) :
    code (exit n b) (pair (!b))=states b 0 := by
  rw [put];cases b <;> rfl

theorem first (n : Nat) (b : Bool) :
    takeOne (table schedule (exit n b)) [!b,true]=tape (states b 0) := by
  rw [(span n b).2.2.2.2];cases b <;> rfl

theorem erased (b : Bool) (j : Nat) : states b j=4 ↔ lag b≤j := by
  by_cases q : j<5
  · exact (by decide : ∀u : Bool,∀i : Fin 5,states u i.val=4 ↔ lag u≤i.val) b ⟨j,q⟩
  have e : lag b≤j := by cases b <;> unfold lag <;> split <;> omega
  unfold states
  rw [List.getElem?_eq_none (by cases b <;> simp <;> omega)]
  exact iff_of_true rfl e

theorem valid (n : Nat) (b : Bool) (j : Nat) :
    takeOne (table schedule (beginTurn n b+j)) (tape (states b j))=tape (states b (j+1)) := by
  by_cases l : j<5
  · have a : ∀v : Bool,∀i : Fin 5,
        takeOne (table schedule ((beginTurn 0 v+i.val)%7)) (tape (states v i.val))=
          tape (states v (i.val+1)) := by decide +kernel
    rw [tableAt,show (beginTurn n b+j)%7=(beginTurn 0 b+j)%7 by
      unfold beginTurn exit;omega]
    exact a b ⟨j,l⟩
  have e : lag b≤j := by cases b <;> simp [lag] <;> omega
  rw [(erased b _).mpr e,(erased b _).mpr (by omega)]
  rfl

theorem continuation (n : Nat) (b : Bool) (j : Nat) :
    state code (beginTurn n b) (states b 0) j=states b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [state,ih,code,Queue.feed,valid,Queue.tape.round]

theorem amount (n : Nat) (b : Bool) : empty n b=7*n+(if b then 3 else 10) := by
  cases b <;> simp [empty,beginTurn,exit,lag] <;> omega

end Rule30.TagRelay.Loop
