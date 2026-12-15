import Rule30.TagRelayLoopSource

/-! Any visit to either generated head accepts the counterfactual
one-site change. The edited queue then returns to the same station
on the ordinary schedule with the correct remaining western tape. -/
namespace Rule30.TagRelay.Loop

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (tape)
open HiddenTile.Ivy.Fifo (table line)

def tick (k : Nat) := period*k
def cut (n : Nat) (b : Bool) := tick (exit n b)
def restart (n : Nat) (b : Bool) := tick (beginTurn n b)
def edited (x : Row) (n : Nat) (b : Bool) (t : Nat) : Row :=
  if t<cut n b then run x t else run (head (run x (cut n b))) (t-cut n b)
def Ready (x : Row) := Queue.Loaded x schedule [true]

def tailCode (i : Nat) : Feed := fun j => code (i+j)

variable {x : Row} {n j t : Nat} {b : Bool}

theorem Ready.stage (h : Ready x) (k : Nat) :
    Aligned (run x (tick k)) code k (live k) := by
  have g : Aligned x (Queue.feed schedule) 0 (Queue.input [true]) := h
  have w := g.after k
  rw [Queue.stateAt fits,loop,Queue.tape.round,Nat.zero_add] at w
  exact w

theorem Ready.cycle (h : Ready x) (n : Nat) (b : Bool) :
    Cycle (run x (cut n b)) (pair b) (code (exit n b)) (supply code (beginTurn n b)) := by
  have z := (h.stage (exit n b)).ready
  rw [(span n b).2.1] at z
  exact z

theorem atCut (x : Row) (n : Nat) (b : Bool) :
    edited x n b (cut n b)=head (run x (cut n b)) := by
  rw [edited,if_neg (by omega),Nat.sub_self,run]

theorem change (x : Row) (n : Nat) (b : Bool) (i : Int) :
    edited x n b (cut n b) i≠run x (cut n b) i ↔ i=4 := by
  rw [atCut,one]

theorem after (x : Row) (n : Nat) (b : Bool) (t : Nat) :
    edited x n b (cut n b+t)=run (head (run x (cut n b))) t := by
  rw [edited,if_neg (by omega),Nat.add_sub_cancel_left]

theorem restart_eq (n : Nat) (b : Bool) : restart n b=cut n b+period := by
  rw [restart,tick,beginTurn,Nat.mul_succ];rfl

theorem later (x : Row) (n : Nat) (b : Bool) (t : Nat) :
    edited x n b (restart n b+t)=run (edited x n b (restart n b)) t := by
  rw [restart_eq,Nat.add_assoc,after,after,run_add]

theorem Ready.continued (h : Ready x) (n : Nat) (b : Bool) :
    Aligned (edited x n b (restart n b)) code (beginTurn n b) (states b 0) := by
  have z := repaired (h.cycle n b)
  rw [enter] at z
  rw [restart_eq,after]
  exact z

theorem Ready.follow (h : Ready x) (n : Nat) (b : Bool) (j : Nat) :
    Aligned (edited x n b (tick (beginTurn n b+j))) code (beginTurn n b+j) (states b j) := by
  have g := (h.continued n b).after j
  rw [continuation] at g
  rw [show tick (beginTurn n b+j)=restart n b+period*j by rw [tick,Nat.mul_add];rfl,later]
  exact g

/-- The deleted head was generated on the preceding turn, which started
with a singleton and appended two digits. Both branches now face [1]. -/
theorem Ready.pop (h : Ready x) (n : Nat) (b : Bool) :
    line schedule [true] (exit n b-1)=[true] ∧ table schedule (exit n b-1)=[b,true] ∧
    run x (tick (exit n b-1)) 4=false ∧
    line schedule [true] (exit n b)=[b,true] ∧ table schedule (exit n b)=[true] ∧
    run x (cut n b) 4=(!b) ∧ edited x n b (cut n b) 4=b ∧
    run x (cut n b) 6=true ∧ edited x n b (cut n b) 6=true ∧
    line schedule [true] (beginTurn n b)=[true]++(if run x (cut n b) 4 then [] else [true]) ∧
    tape (states b 0)=[true]++(if edited x n b (cut n b) 4 then [] else [true]) ∧
    run x (restart n b) 6=b ∧ edited x n b (restart n b) 6=(!b) := by
  obtain ⟨p,c,r,m⟩ := donor n b
  obtain ⟨s,_,v,_,_⟩ := span n b
  have a := Packet.cells (h.stage (exit n b-1))
  have z := Packet.cells (h.stage (beginTurn n b))
  have q := Packet.cells (h.continued n b)
  rw [s] at a
  rw [v] at z
  obtain ⟨g,j,l,_⟩ := read (h.cycle n b)
  refine ⟨p,c,a.1,r,m,g,by rw [atCut];exact j,l,?_,?_⟩
  · rw [atCut,head,Recurrent.toggle,if_neg (by decide),l]
  rw [g,atCut,j,loop,v,show run x (restart n b) 6=_ from z.2.1,q.2.1]
  cases b <;> decide

theorem Ready.pre (h : Ready x) (n : Nat) (b : Bool) (u : t≤restart n b) :
    edited x n b t sensor=run x t sensor := by
  by_cases l : t<cut n b
  · rw [edited,if_pos l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [after,run_add]
  rw [restart_eq] at u
  exact same (h.cycle n b) (by omega)

theorem tailSupply (i k : Nat) : supply (tailCode i) k=supply code (i+k) := by
  have e (d : Nat) : build (tailCode i) k d=build code (i+k) d := by
    induction d generalizing k with
    | zero => rfl
    | succ d ih =>
      rw [build,build,ih,Nat.add_assoc i k 1]
      rfl
  funext j
  rw [supply,supply,e]

theorem tailState (i : Nat) (s : Value) (k : Nat) :
    state (tailCode i) 0 s k=state code i s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,state,ih,Nat.zero_add];rfl

theorem tailRhythm (i t : Nat) : rhythm code (tick i+t)=rhythm (tailCode i) t := by
  rw [tick,rhythm,rhythm,Nat.mul_add_div (by decide : 0<period),Nat.mul_add_mod,
    note,note,tailSupply]

theorem Ready.resume (h : Ready x) (n : Nat) (b : Bool) :
    Aligned (edited x n b (restart n b)) (tailCode (beginTurn n b)) 0 (states b 0) := by
  rw [Aligned,tailSupply,Nat.add_zero]
  exact h.continued n b

end Rule30.TagRelay.Loop
