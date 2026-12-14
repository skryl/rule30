import Rule30.WatchRearm

/-!
Load an arbitrary binary operation from a cleared register into
live storage. All selectors cost exactly 206 ticks. No information
about the right word at entry is needed.
-/
namespace Rule30.Watched.Control.Store.Replay

open Gates (Op result)

def route (g : Op) : List Nat :=
  match g.val with
  | 0 => [5,8,3,4,5,6,3,8,8,6,9,9,1,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 1 => [4,1,2,2,6,9,5,1,8,7,9,5,9,8,8,4,8,8,9,7,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 2 => [1,3,7,7,6,5,9,9,5,6,7,8,7,7,5,7,5,7,7,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 3 => [9,3,2,8,7,4,4,4,7,7,8,5,7,8,1,5,4,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 4 => [5,8,7,9,8,9,1,4,5,7,5,9,7,9,7,9,7,8,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 5 => [2,8,5,6,9,5,5,6,3,9,8,9,8,8,9,5,6,7,9,9,9,1,1,5,9,3,3,3,3,3]
  | 6 => [2,8,5,6,9,5,5,6,3,9,8,9,8,8,7,6,8,8,6,3,2,5,3,3,3,3,3,3,3,3,3,3,3,3]
  | 7 => [2,8,5,6,9,5,5,6,3,8,5,8,3,8,9,3,8,4,9,9,6,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 8 => [2,8,5,6,9,5,5,6,3,9,8,9,8,9,6,5,9,8,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 9 => [9,9,9,9,7,8,9,8,6,5,9,8,5,8,9,9,9,4,7,5,7,1,7,3,3,3,3]
  | 10 => [9,9,9,9,7,8,9,8,6,5,9,9,6,7,7,8,5,5,8,7,3,3,3,3,3,3,3,3,3]
  | 11 => [5,8,7,9,8,9,1,4,5,7,5,9,7,9,7,9,6,8,7,4,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 12 => [1,3,4,3,8,8,5,6,5,7,5,7,7,6,9,4,3,5,7,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 13 => [1,3,7,7,6,5,9,9,5,6,7,8,7,7,7,5,9,7,7,8,9,8,8,1,9,3,3,3,3]
  | 14 => [3,7,4,7,3,3,5,3,9,8,9,5,5,7,7,9,5,7,7,7,3,3,9,7,3,3,3,3,3,3,3,3,3,3]
  | _ => [5,8,3,4,5,6,3,8,8,6,9,9,1,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

def sample (a b : Bool) := feed (plan (assemble (Recall.ops a b))) warm

def saved (w : Nat) (a b : Bool) := memory (Recall.ops a b) (fresh w)

def read (g : Op) (z : Nat) := out (route g) (z <<< 1)

def finish (g : Op) (w : Nat) (a b : Bool) := read g (saved w a b)

def access (g : Op) : Nat :=
  match g.val with
  | 0 => 50
  | 1 => 41
  | 2 => 39
  | 3 => 42
  | 4 => 70
  | 5 => 88
  | 6 => 71
  | 7 => 66
  | 8 => 33
  | 9 => 46
  | 10 => 43
  | 11 => 52
  | 12 => 68
  | 13 => 40
  | 14 => 45
  | _ => 34

theorem cost_route : ∀ g : Op, (plan (route g)).length=206 := by decide +kernel

private theorem table_low : ∀ a b : Bool, sample a b%2^32=0xaaaaaaa4 := by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem table_pos : ∀ g : Op, 33≤access g ∧ access g≤88 ∧
    ∀ a b : Bool, (sample a b).testBit (access g-1)=result g a b := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
private theorem table : ∀ g : Op, ∀ a b : Bool,
    legal (route g) (sample a b)=true ∧
    fits (feed (plan (route g)) (sample a b)) (result g a b)=true := by decide +kernel

theorem normal (w : Nat) (a b : Bool) : Match (saved w a b <<< 1) (sample a b) 222 := by
  have k : (plan (assemble (Recall.ops a b))).length=300 := trace_length _
  have z : Match (fresh w <<< 1) warm (222+(plan (assemble (Recall.ops a b))).length) := by
    rw [k]
    exact synced w
  have m := (transfer _ z).2
  rw [trace _ (armed w) (by simp [Recall.ops,runs,exit])] at m
  exact m

theorem shared (w : Nat) (a b : Bool) :
    (saved w a b <<< 1)%2^32=0xaaaaaaa4 :=
  (Match.clip (n:=32) (fun i hi => normal w a b i (by omega))).trans (table_low a b)

theorem position (g : Op) (w : Nat) (a b : Bool) :
    33≤access g ∧ access g≤88 ∧ (saved w a b).testBit (access g-2)=result g a b := by
  obtain ⟨l,r,p⟩ := table_pos g
  refine ⟨l,r,?_⟩
  have e := (normal w a b (access g-1) (by omega)).trans (p a b)
  simpa [Nat.testBit_shiftLeft,show 1≤access g-1 by omega] using e

theorem readout (g : Op) (cs : List Nat) (w : Nat) (a b : Bool) :
    Held (finish g w a b) (result g a b) ∧
    Gap (input (route g++cs) (saved w a b)) 206 (input cs (finish g w a b)) ∧
    finish g w a b <<< 1=feed (plan (route g)) (saved w a b <<< 1) := by
  have m : Match (saved w a b <<< 1) (sample a b) (16+(plan (route g)).length) := by
    rw [cost_route]
    exact normal w a b
  obtain ⟨u,v⟩ := table g a b
  obtain ⟨i,j,_,t⟩ := Replay.restore (route g) cs (by decide) m u v
  rw [cost_route] at j
  exact ⟨i,j,t⟩

end Rule30.Watched.Control.Store.Replay
