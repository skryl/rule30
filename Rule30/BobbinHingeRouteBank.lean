import Rule30.BobbinHingePackets

/-! Six neutral sweeps select short lists of digits. Two additional sweeps separate all three destinations. A short correction in each recipe also restores the fourth cursor history. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

open Fifo.Gear.Counter.Exit (trace trace_eq)

private theorem batch (i : Lane) (w : List Key) :
    Holds (six i) (w.flatMap entry) (w.flatMap (result i)) := by
  induction w with
  | nil => exact ⟨Fifo.Action.none _,(Fifo.Drift.Sends.empty _).2⟩
  | cons k w h =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (sample i k).append h

private theorem ends (i j : Lane) (r : Digit) :
    Holds (two i) ((recipe j r).flatMap (result i)) (if i=j then [r] else []) := by
  apply Fifo.Scale.pass.sound
  decide +revert +kernel

theorem sends (i j : Lane) (r : Digit) :
    Holds (outlet (lane i)) (packet j r) (if i=j then [r] else []) := by
  have h := batch i (recipe j r)
  have g := ends i j r
  have y : outlet (lane i)=six i++two i := (List.take_append_drop ..).symm
  rw [Holds,y,packet,Fifo.Action.extend,Fifo.Action.below.append,h.1,h.2,g.1,g.2]
  exact ⟨rfl,rfl⟩

def cursor : List Key → Tape → List Tape → Bool
  | [],s,[] => s==outlet .down
  | k::w,s,t::ts => trace s (entry k)==t && cursor w t ts
  | _,_,_ => false

private theorem valid {w : List Key} {s : Tape} {ts : List Tape}
    (h : cursor w s ts=true) : act (w.flatMap entry) s=outlet .down := by
  induction w generalizing s ts with
  | nil =>
    cases ts
    · rw [cursor,beq_iff_eq] at h
      rw [List.flatMap_nil,Fifo.Action.none,h]
    contradiction
  | cons k w ih =>
    cases ts
    · contradiction
    rw [cursor,Bool.and_eq_true,beq_iff_eq,trace_eq] at h
    rw [List.flatMap_cons,Fifo.Action.append,h.1]
    exact ih h.2

def table (i : Lane) (r : Digit) : List Tape :=
  match i.val,r.val with
  | 0,0 => [[1,3,4,4,1,4],[1,3,4,0,3,1],[1,3,4,1,1,1],[1,3,4,2,2,2],[1,3,4,1,2,3],[1,3,4,2,3,2],[1,3,4,3,4,2]]
  | 0,1 => [[1,3,4,4,0,4],[1,3,4,0,2,1],[1,3,4,1,0,4],[1,3,4,2,1,2],[1,3,4,3,2,2],[1,3,4,2,3,2],[1,3,4,3,4,2]]
  | 0,2 => [[1,3,4,4,2,4],[1,3,4,3,4,2]]
  | 0,3 => [[1,3,4,4,3,4],[1,3,4,0,0,2],[1,3,4,4,2,2],[1,3,4,0,4,2],[1,3,4,1,2,3],[1,3,4,2,3,2],[1,3,4,3,4,2]]
  | 0,_ => [[1,3,4,4,3,1],[1,3,4,0,0,4],[1,3,4,1,3,0],[1,3,4,0,4,2],[1,3,4,1,2,3],[1,3,4,2,3,2],[1,3,4,3,4,2]]
  | 1,0 => [[1,3,4,3,3,1],[1,3,0,2,2,2],[1,3,0,0,4,3],[1,3,1,1,2,4],[1,3,2,4,0,1],[1,3,3,4,2,0],[1,3,4,3,4,2]]
  | 1,1 => [[1,3,4,0,1,2],[1,3,0,4,4,1],[1,3,1,0,1,0],[1,3,2,3,0,4],[1,3,2,2,1,2],[1,3,2,1,1,4],[1,3,2,0,3,1],[1,3,3,0,1,3],[1,3,4,4,2,3],[1,3,4,3,2,2],[1,3,0,2,1,0],[1,3,1,3,4,4],[1,3,2,1,4,2],[1,3,2,0,1,2],[1,3,2,4,0,1],[1,3,3,4,2,0],[1,3,4,3,4,2]]
  | 1,2 => [[1,3,4,0,3,2],[1,3,0,4,1,4],[1,3,1,0,3,3],[1,3,2,3,2,3],[1,3,2,2,3,4],[1,3,2,1,3,3],[1,3,2,0,0,2],[1,3,2,4,4,1],[1,3,3,4,1,3],[1,3,4,3,3,4],[1,3,4,2,1,3],[1,3,0,1,3,2],[1,3,1,2,1,4],[1,3,2,0,1,2],[1,3,2,4,0,1],[1,3,3,4,2,0],[1,3,4,3,4,2]]
  | 1,3 => [[1,3,4,4,4,2],[1,3,4,3,4,2]]
  | 1,_ => [[1,3,4,2,3,1],[1,3,0,1,0,2],[1,3,1,2,3,3],[1,3,1,1,2,4],[1,3,2,4,0,1],[1,3,3,4,2,0],[1,3,4,3,4,2]]
  | _,0 => [[1,3,4,0,4,1],[1,3,4,1,2,2],[1,3,4,2,3,1],[1,3,4,3,4,1],[1,3,4,4,2,4],[1,3,4,0,3,1],[1,3,4,1,3,0],[1,3,0,2,2,2],[1,3,1,2,4,2],[1,3,1,2,2,0],[1,3,2,0,2,3],[1,3,3,0,0,2],[1,3,4,3,4,2]]
  | _,1 => [[1,3,4,3,4,1],[1,3,4,4,2,4],[1,3,4,0,4,4],[1,3,4,1,2,0],[1,3,4,2,3,4],[1,3,0,3,2,0],[1,3,1,3,4,2],[1,3,2,1,2,1],[1,3,3,0,2,3],[1,3,3,1,2,1],[1,3,3,2,3,2],[1,3,3,3,0,0],[1,3,4,2,4,3],[1,3,0,1,1,3],[1,3,0,4,1,3],[1,3,1,0,3,2],[1,3,2,3,2,2],[1,3,3,3,4,0],[1,3,3,4,3,0],[1,3,3,0,0,2],[1,3,4,3,4,2]]
  | _,2 => [[1,3,4,3,2,4],[1,3,4,4,0,0],[1,3,4,0,2,2],[1,3,4,1,0,0],[1,3,4,2,1,3],[1,3,0,3,0,1],[1,3,1,3,2,4],[1,3,2,1,0,3],[1,3,3,0,0,0],[1,3,3,1,0,2],[1,3,3,2,1,3],[1,3,3,3,3,0],[1,3,3,4,2,0],[1,3,4,3,4,2],[1,3,0,2,3,1],[1,3,0,0,0,1],[1,3,1,1,3,3],[1,3,2,4,1,4],[1,3,3,4,3,0],[1,3,3,0,0,2],[1,3,4,3,4,2]]
  | _,3 => [[1,3,4,0,1,2],[1,3,4,1,4,1],[1,3,4,2,0,3],[1,3,4,3,1,0],[1,3,4,4,4,2],[1,3,4,0,0,1],[1,3,4,1,0,0],[1,3,4,2,1,2],[1,3,0,3,0,0],[1,3,0,1,4,2],[1,3,1,2,2,0],[1,3,2,0,2,3],[1,3,3,0,0,2],[1,3,4,3,4,2]]
  | _,_ => [[1,3,4,1,0,0],[1,3,4,2,1,3],[1,3,4,3,2,3],[1,3,4,4,0,4],[1,3,4,0,2,1],[1,3,4,1,2,0],[1,3,0,2,1,4],[1,3,1,2,3,2],[1,3,2,0,1,1],[1,3,2,0,2,3],[1,3,3,0,0,2],[1,3,4,3,4,2]]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 18000000 in
theorem fourth (i : Lane) (r : Digit) :
    act (packet i r) (outlet .down)=outlet .down := by
  apply valid (w:=recipe i r) (ts:=table i r)
  have u : ∀i : Lane,i=0 ∨ i=1 ∨ i=2 := by decide
  have v : ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide
  rcases u i with rfl|rfl|rfl <;> rcases v r with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Hinge.Junction
