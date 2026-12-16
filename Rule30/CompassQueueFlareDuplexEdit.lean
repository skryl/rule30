import Rule30.CompassQueueFlareDuplex

/-!
The first stored head switches an ordinary run to its counterfactual
on all sites. The same change works on a completely generated word
after any number of full rewrites of the productive queue.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
open Mill (trace First double splice)
open Mill.Socket (Hit Quiet clock)
set_option Elab.async false

def switched (a b : Bool) := Copy.flip (run (board a b) 5) 25
def seen (a b : Bool) := splice (trace (board a b) 2) (trace (switched a b) 2) 5
def change (r : Nat) := Copy.flip (run (board true true) (44*r+5)) 25
def stream (r : Nat) :=
  splice (trace (board true true) 2) (trace (change r) 2) (44*r+5)

variable {a b : Bool} {i j r t : Nat}

theorem continuation (a b : Bool) (t : Nat) :
    run (switched a b) t=run (board (!a) b) (5+t) := by
  rw [switched,exchanged,run_add]

theorem matched (a b : Bool) : seen a b=trace (board (!a) b) 2 := by
  funext t
  rw [seen,splice,trace,trace,trace]
  split
  · exact (Mill.Gate.cone (literal a b).1 (by omega)).symm
  rw [continuation,Nat.add_sub_of_le (by omega)]

theorem both :
    First (double (trace (board false false) 2)) 50 ∧
    First (double (seen false false)) 94 ∧
    First (double (seen true false)) 50 ∧
    Quiet (seen false true) := by
  rw [matched,matched,matched]
  exact ⟨early false,late,early false,quiet⟩

theorem changed (r : Nat) : change r=run (board false true) 5 := by
  rw [change,run_add,returns,exchanged];rfl

theorem exchangedPanel (r : Nat) :
    current true true r=tape true true ∧ panel (change r)=tape false true ∧
    (∀ j,change r j≠run (board true true) (44*r+5) j ↔ j=25) ∧
    (∀ t,run (change r) t=run (board false true) (5+t)) := by
  refine ⟨queue (by exact productive _ ) |>.trans ?_,?_,?_,?_⟩
  · rw [returned];rfl
  · rw [changed];exact original _ _
  · intro i;rw [change,Copy.flip];split <;> simp_all
  intro u;rw [changed,run_add]

theorem history (r : Nat) :
    stream r=splice (trace (board true true) 2) (trace (board false true) 2) (44*r) := by
  funext t
  rw [stream,splice,splice]
  by_cases l : t<44*r
  · rw [if_pos l,if_pos (by omega)]
  rw [if_neg l]
  split
  · rw [show t=44*r+(t-44*r) by omega,trace,run_add,returns,Nat.add_sub_cancel_left,trace]
    exact (Mill.Gate.cone (literal true true).1 (t:=t-44*r) (j:=2) (by omega)).symm
  rw [trace,(exchangedPanel r).2.2.2,show 5+(t-(44*r+5))=t-44*r by omega];rfl

theorem causal (r : Nat) :
    current true true r=tape true true ∧
    (0<r → current true true r=(writes true true (8*r)).drop (8*r-4)) ∧
    panel (change r)=tape false true ∧
    (∀ t,¬double (trace (board true true) 2) t) ∧
    First (double (stream r)) (stamp (8*r+9)) := by
  have q := exchangedPanel r
  refine ⟨q.1,fresh (productive _),q.2.1,quiet.absent,?_⟩
  rw [history,later,show 44*r=11*(4*r) by omega]
  exact ((alarm (a:=false) (b:=true) rfl).later quiet (4*r)).first

theorem afterChange (r j : Nat) (u : ¬CTS.halted (source false true j)) :
    (source false true j).tape.head?=
      some (run (change r) (stamp j-5) (reader (8*r+j))) := by
  have l : 5≤stamp j := by
    by_cases e : j=0
    · subst j;decide
    exact Nat.le_of_lt (increasing (by omega : 0<j))
  rw [(exchangedPanel r).2.2.2,Nat.add_sub_of_le l,sameReader]
  exact heads u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duplex
