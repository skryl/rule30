import Rule30.BobbinLogicReturnRaceTimer

/-! A bit selects an arbitrary word while a second bank stays
literally unchanged. A stored right bank uses only 0 and 2. A
stored left bank uses only 0 and 1. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

def signal (b : Bool) : Tape :=
  if b then [0,1,4,0,1,4,0,0] else [0,1,0,4,0,0,0,0]

def Stored (right : Bool) (u : Tape) :=
  ∀i∈u,i=0 ∨ i=(if right then 2 else 1)

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [2,0,0,0,2,2,2,2,0,2,0,0,0,2,2,2,2,0,2,2,2,0,0,2,2,2,0,0,0,0,2,0,2,2,0,2,0,0,0,0,2,2,0,0,2,2,0,2,0,0,0,0,2,2,2,2,0,0,2,2,0,2,2,2,2,0,0,0,0,2,2,0,0,2,2,2,0,2,0,2,2,0,2,0,0,0,0,2,0,0,2,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | false, ⟨1,_⟩ => [2,0,0,2,2,2,0,0,2,0,2,2,0,2,2,2,2,0,2,2,2,0,2,0,2,0,0,0,2,2,2,2,0,0,0,0,2,2,0,0,2,2,0,0,0,2,0,2,2,2,2,0,0,2,2,2,0,0,2,2,2,2,0,2,2,2,0,0,0,0,2,0,0,2,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | false, ⟨2,_⟩ => [2,0,0,2,2,2,0,0,2,0,2,2,2,2,0,0,2,2,2,0,2,2,0,2,2,0,0,0,2,2,2,0,0,0,0,2,0,2,2,0,2,2,0,0,0,0,2,2,2,0,2,2,0,0,0,0,2,2,2,0,2,2,2,2,0,2,0,2,2,0,0,0,2,2,0,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | false, ⟨3,_⟩ => [2,0,0,0,2,2,2,2,0,2,0,0,2,2,2,0,2,2,2,0,2,2,0,0,2,0,2,0,0,0,2,2,2,2,0,0,0,0,2,2,2,2,0,2,2,2,0,2,2,2,2,0,2,2,2,0,2,2,0,0,2,0,2,2,0,2,0,2,2,0,0,2,2,2,0,2,0,2,2,0,2,0,0,0,0,2,0,0,2,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | false, _ => [2,0,0,0,2,2,2,2,0,2,0,0,2,2,2,0,2,2,2,0,2,2,0,0,2,0,0,0,2,0,2,2,2,2,0,0,2,2,2,2,0,2,2,0,2,2,2,0,0,2,2,2,0,0,2,2,2,2,0,2,0,2,2,2,0,2,0,0,0,2,2,2,2,0,0,0,2,0,0,0,0,2,0,2,2,0,0,0,2,2,0,0,2,2,2,0,0,0,0,2,2,0,0,0,2,2,2,2]
  | true, ⟨0,_⟩ => [2,0,0,0,2,2,2,2,0,2,0,0,2,2,2,0,2,2,2,0,2,2,0,0,2,0,0,0,2,2,0,2,2,0,0,0,0,2,2,2,0,2,2,0,2,0,0,0,2,2,0,2,2,2,2,0,2,0,2,2,2,2,0,2,2,2,0,0,0,0,2,0,0,0,0,2,2,2,0,2,0,2,0,0,2,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | true, ⟨1,_⟩ => [2,0,0,2,2,2,0,0,2,0,2,0,2,2,2,2,0,0,2,0,0,2,0,2,2,0,0,2,2,0,2,2,2,2,0,0,0,2,2,2,2,0,0,2,2,2,0,0,2,2,0,2,0,2,2,0,0,2,2,2,0,2,0,2,2,0,2,0,0,0,0,2,0,0,2,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | true, ⟨2,_⟩ => [2,0,0,0,2,2,2,2,0,2,0,0,2,2,2,0,2,2,2,0,2,2,0,0,0,2,2,0,2,0,2,2,0,2,2,0,2,2,2,0,0,0,2,2,0,0,0,0,2,0,2,2,0,0,0,0,2,2,2,2,0,2,2,0,2,2,2,2,0,2,2,2,0,0,2,2,2,2,0,2,2,2,0,0,0,0,2,0,0,2,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | true, ⟨3,_⟩ => [2,0,0,0,2,2,2,2,0,2,0,0,0,2,2,2,2,0,2,2,2,0,0,2,0,0,0,0,2,2,2,0,2,0,0,2,2,2,0,2,2,2,0,0,0,0,2,0,2,0,0,0,2,2,2,0,0,0,0,2,0,2,2,0,0,2,2,0,0,0,0,2,2,2,0,2,2,2,2,0,2,0,2,2,0,0,0,2,2,0,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]
  | true, _ => [2,0,0,0,2,2,2,2,0,2,0,0,0,2,2,2,2,0,0,2,2,0,2,2,0,0,0,0,2,2,0,2,2,2,0,0,2,0,0,0,2,0,0,0,0,2,0,0,2,2,0,2,0,2,2,0,0,2,2,2,0,2,0,2,2,0,2,0,0,0,0,2,0,0,2,2,2,2,0,0,0,2,2,0,0,0,2,2,2,2]

theorem packet.stored (b : Bool) (i : Digit) : Stored true (packet b i) := by
  unfold Stored
  decide +revert +kernel

theorem packet.fires (b c : Bool) (i : Digit) :
    Sends (signal c) (packet b i) (signal c) (if b=c then [i] else []) := by
  apply Reel.sound
  cases b <;> cases c <;> decide +revert +kernel

variable {a : Bool} {u v : Tape}

theorem Stored.nil (a : Bool) : Stored a [] := by simp [Stored]

theorem Stored.append (x : Stored a u) (y : Stored a v) : Stored a (u++v) :=
  fun i h => (List.mem_append.mp h).elim (x i) (y i)

theorem Stored.build (f : Digit → Tape) (h : ∀i,Stored a (f i)) (u : Tape) :
    Stored a (u.flatMap f) := by
  induction u with
  | nil => exact .nil _
  | cons i u ih => exact (h i).append ih

theorem Stored.idle (x : Stored a u) : Idle u := by
  intro i h
  rcases x i h with e|e
  · exact .inl e
  right
  cases a <;> simp [e]

theorem Stored.flip (x : Stored a u) : Stored (!a) (swap u) := by
  intro i g
  obtain ⟨k,h,rfl⟩ := List.mem_map.mp g
  rcases x k h with rfl|rfl <;> cases a <;> decide

theorem fixed (b : Bool) (x : Stored false u) :
    Sends (signal b) u (signal b) u := by
  induction u with
  | nil => exact Sends.empty _
  | cons i u ih =>
    have j : Sends (signal b) [i] (signal b) [i] := by
      rcases x i (List.mem_cons_self ..) with rfl|rfl <;> cases b <;> exact ⟨rfl,rfl⟩
    exact j.join (ih fun d h => x d (List.mem_cons_of_mem i h))

theorem flip (x : Stored a u) : Sends [0] u [0] (swap u) := by
  apply Sends.row
  rw [send,x.idle.born,Energy.install]

theorem twice (x : Stored a u) : Sends [0] (swap u) [0] u := by
  apply Sends.row
  rw [send,x.idle.twice,Energy.install]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
