import Rule30.TwoRenewal

/-!
Five certified devices for comparing a pair of independent raw bits.
Setup takes two turns. Each input takes four turns. The packet keeps
a sticky success and a sticky mismatch independently.
-/
namespace Rule30.Two.Renewal.Compare
open Feedback Feedback.Five Feedback.Five.Latch Control Recurrent

abbrev Part := Fin 5

def index (side bit : Bool) : Part := if side then if bit then 4 else 3
  else if bit then 2 else 1

def opcode (k : Part) : Nat := [53981,165510,427654,184645,446789][k.val]!
def tail (k : Part) := if k=0 then [140453] else [140453,140453,140453]
def codes (k : Part) := opcode k :: tail k

def action (k : Part) (s : State) : State := [
  [2,2,3,1,3],
  [0,0,2,1,2],
  [4,0,2,3,4],
  [3,4,0,3,4],
  [3,3,0,4,4]][k.val]![s.val]!

def plans (k : Part) (s : State) : Dense.Steps := [
  [(7,"33133"),(9,"31333")],
  [(10,"13333"),(10,"33133")],
  [(9,"13333"),(8,"31333")],
  [(9,"13333"),(10,"13333")],
  [(9,"31333"),(8,"31333")],
  [(9,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(7,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(9,"13333"),(7,"13333"),(6,"31333"),(9,"31333")],
  [(8,"13333"),(8,"13333"),(10,"31333"),(10,"33313")],
  [(12,"31333"),(7,"13333"),(6,"31333"),(9,"31333")],
  [(11,"33313"),(10,"33133"),(8,"13333"),(8,"13333")],
  [(10,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(9,"13333"),(7,"13333"),(6,"31333"),(9,"31333")],
  [(7,"13333"),(6,"31333"),(9,"31333"),(8,"13333")],
  [(9,"31333"),(9,"13333"),(8,"13333"),(8,"13333")],
  [(9,"13333"),(6,"13333"),(9,"31333"),(8,"13333")],
  [(7,"13333"),(7,"13333"),(8,"13333"),(8,"13333")],
  [(10,"13333"),(12,"13333"),(11,"33331"),(11,"33313")],
  [(6,"13333"),(6,"13333"),(9,"31333"),(8,"13333")],
  [(10,"31333"),(12,"13333"),(13,"31333"),(16,"31333")],
  [(9,"33313"),(9,"33133"),(10,"33133"),(8,"13333")],
  [(10,"13333"),(12,"33331"),(12,"13333"),(12,"33133")],
  [(8,"13333"),(8,"13333"),(8,"13333"),(10,"31333")],
  [(7,"13333"),(7,"13333"),(8,"13333"),(8,"13333")],
  [(12,"31333"),(11,"13333"),(8,"13333"),(8,"13333")]][5*k.val+s.val]!

set_option maxHeartbeats 3000000 in
theorem safe (k : Part) : (codes k).all Dense.safe=true := by decide +revert +kernel

set_option maxHeartbeats 8000000 in
theorem checked (k : Part) (s : State) :
    Five.check (action k s) (codes k) (plans k s) 8 (packet s)=true := by
  decide +revert +kernel

def op (k : Part) : Device where
  tape := codes k
  action := action k
  safe := safe k
  run := fun {_ _ s} h => Five.run_all (qs:=codes k) (ps:=plans k s) (s:=action k s)
    (safe k) h.base h.data (checked k s)

def loadBit (side bit : Bool) := op (index side bit)
def bitGate (a b : Bool) := (op 0).seq ((loadBit false a).seq (loadBit true b))

theorem load_cost (side bit : Bool) : (loadBit side bit).cost=4 := by
  decide +revert +kernel

theorem bit_cost (a b : Bool) : (bitGate a b).cost=10 := by
  rw [bitGate,Device.cost_seq,Device.cost_seq,load_cost,load_cost];rfl

theorem bit_law (a b w v : Bool) :
    (bitGate a b).action (level w v)=level w (v && (a==b)) := by
  decide +revert +kernel

end Rule30.Two.Renewal.Compare
