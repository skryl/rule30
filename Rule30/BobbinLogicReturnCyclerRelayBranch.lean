import Rule30.BobbinLogicReturnCyclerRelayRead

/-! A common continuation reads the *new* count after increment.
The two admitted residues are 0 and 2. Both old guards and all
old counted highs disappear from the running source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
open Action (act rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 17000000

def label (b : Bool) := if b then 2 else 0
def signal (b : Bool) : Tape := if b then [1,4,3,0] else [4,3,0,0]
def clear (b : Bool) : Tape :=
  if b then [4,2,0,1,2,0,0,0,1,3,3,4,0,1,1,1,1,0,3,1,1,4,4,3,1,1,0,0,0,0] else [0,4,1,4,4,0,0,2,0,2,3,3,4,3,2,2,4,2,4,2,4,3,0,3,4,4,3,4,1,0]
def rest (b : Bool) : Tape :=
  if b then [4,3,2,0,4,0,2,2,4,3,2,0,3,4,2,1,3,1,1,2,1,4,3,4,1,0,3,0,0,0,0] else [3,1,4,0,0,1,4,3,2,0,2,3,3,1,1,4,0,1,3,4,1,0,1,3,0,3,2,2,0,1,4]
def flow (b : Bool) := 4::(signal b++clear b)

theorem base (b : Bool) :
    Sends (flow b) (fields true (label b)) (signal b++rest b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem excess (l : Tape) (h : l≠[]) : Sends l (Reel.ticks 3 5) l [] := by
  cases l with
  | nil => contradiction
  | cons p l =>
    have g : send p (Reel.ticks 3 5)=⟨p,[]⟩ := (show ∀x : Digit,send x (Reel.ticks 3 5)=⟨x,[]⟩ by decide +kernel) p
    exact (Sends.row g).thenRun (Sends.empty _)

theorem insert (b : Bool) (n : Nat)
    (e : Sends (flow b) (fields true n) (signal b++rest b) []) :
    Sends (flow b) (fields true (n+5)) (signal b++rest b) [] := by
  have g := excess (act (markL true++Reel.ticks 3 n) (flow b))
    (by intro a; have d := congrArg List.length a;rw [Action.length] at d;contradiction)
  rw [fields,Reel.ticks_add,←List.append_assoc _ (Reel.ticks 3 n)]
  rw [fields] at e
  unfold Sends at e ⊢
  simp only [Action.append,Action.below.product] at e
  have a := g.1
  have d := g.2
  simp only [Action.append] at a d
  simpa only [Action.append,Action.below.product,a,d,List.append_nil] using e

theorem empty {b : Bool} {n : Nat} (e : n%5=label b) :
    Sends (flow b) (fields true n) (signal b++rest b) [] := by
  have all (j : Nat) :
      Sends (flow b) (fields true (label b+5*j)) (signal b++rest b) [] := by
    induction j with
    | zero => simpa using base b
    | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc];exact insert b _ ih
  have g := all (n/5)
  rw [←e,Nat.mod_add_div] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice
