import Rule30.BobbinLogicTailMirrorCarryPortsBank
import Rule30.ForwardLoomBobbinScaleProgram

/-! The bit selects a subset of the installed registers. On sweep 47
the tape contains exactly the selected total in 0s, with no controller
remaining. Thus any one register is independently testable by source
exhaustion even when all the others are arbitrary. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ports.Test
open Drift (Sends convert realizes)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

def phase (west take : Bool) : Digit :=
  if west then (if take then 3 else 2) else (if take then 0 else 4)
def trail (take : Bool) : Tape := if take then List.replicate 37 0 else Scale.erase
def clock (west take : Bool) := phase west take :: trail take
def amount (take : Bool) (n : Nat) := if take then n else 0

theorem pass (west take : Bool) :
    Sends (clock west take) [if west then 1 else 0] (clock west take) (zeros (amount take 1)) := by
  cases take with
  | false =>
    have e : Sends [phase west false] [if west then 1 else 0] [phase west false] [4] := by
      cases west <;> exact ⟨rfl,rfl⟩
    exact e.thenRun (show Sends Scale.erase [4] Scale.erase [] from Scale.eraseOne)
  | true =>
    apply Reel.sound
    cases west <;> decide +kernel

theorem copies (west take : Bool) (n : Nat) :
    Sends (clock west take) (if west then ones n else zeros n)
      (clock west take) (zeros (amount take n)) := by
  induction n with
  | zero => cases west <;> cases take <;> exact Sends.empty _
  | succ n ih =>
    have e := (pass west take).join ih
    cases west <;> cases take <;> simp only [Bool.false_eq_true,if_false,if_true,
       amount,zeros,ones,List.replicate_succ] at e ⊢ <;> exact e

abbrev Mask := Bool → Bool
abbrev Fields := List (Mask × Nat)

def sum (b : Bool) : Fields → Nat
  | [] => 0
  | (f,n)::t => amount (f b) n + sum b t

def finish (take : Bool) := trail take++[0]
def plan (root : Mask) (p : Bool → Tape) : Fields → Layout
  | [] => .endAt (fun b => ⟨phase true (root b),convert (p b) (finish (root b)) []⟩)
  | (f,n)::t =>
    .more (fun b => convert (p b) (clock false (f b)) []) n
      (plan root (fun b => clock false (f b)) t)

def phases (f : Mask) (b : Bool) := clock true (f b)
def board (f : Mask) (v : Fields) := plan f (phases f) v
def count (r : Bank) (f : Mask) (v : Fields) := amount (f r.low) r.units + sum r.low v

theorem width (west take : Bool) : (clock west take).length=38 := by
  cases take <;> rfl

theorem controlled (b : Bool) (root : Mask) (p : Bool → Tape) (v : Fields)
    (h : (p b).length=38) :
    (goal b (plan root p v)).write=phase true (root b) ∧
      Sends (p b) (goal b (plan root p v)).ones (finish (root b)) (zeros (sum b v)) := by
  induction v generalizing p with
  | nil =>
    refine ⟨rfl,realizes (p b) (finish (root b)) [] ?_⟩
    rw [h]
    cases root b <;> rfl
  | cons u v ih =>
    obtain ⟨f,n⟩ := u
    have a : Sends (p b) (convert (p b) (clock false (f b)) []) (clock false (f b)) [] :=
      realizes _ _ _ (h.trans (width _ _).symm)
    obtain ⟨y,g⟩ := ih (fun c => clock false (f c)) (width _ _)
    refine ⟨y,?_⟩
    have e := (a.join (copies false (f b) n)).join g
    rw [List.nil_append] at e
    rw [sum,zeros,Action.rep.add]
    exact e

theorem total (r : Bank) (f : Mask) (v : Fields) :
    turns (result r (board f v)) 38=⟨0,zeros (count r f v)⟩ := by
  obtain ⟨y,g⟩ := controlled r.low f (phases f) v (width _ _)
  have h := (copies true (f r.low) r.units).join g
  simp only [if_true] at h
  rw [←board] at h
  have e := Scale.closes (p:=phase true (f r.low)) (q:=0)
      (a:=ones r.units++(goal r.low (board f v)).ones) (i:=clock true (f r.low))
      (by rw [h.1];rfl)
  rw [width,h.2] at e
  rw [result,board,pre,y,count,zeros,Action.rep.add]
  exact e

theorem run (r : Bank) (f : Mask) (v : Fields) :
    turns (initial r (board f v)) 47=⟨0,zeros (count r f v)⟩ := by
  rw [show 47=9+38 by rfl,turns.add,Ports.run,total]

theorem halt (r : Bank) (f : Mask) (v : Fields) :
    (∃t,line source (binary r (board f v)) t=[]) ↔ count r f v=0 := by
  rw [Ports.halt,Depth.drop _ 38,total]
  cases count r f v with
  | zero => exact iff_of_true ⟨0,rfl⟩ rfl
  | succ n =>
    have s (m : Nat) : Over (Safe 0) (zeros m) := by
      induction m with
      | zero => exact fun _ h => False.elim (List.not_mem_nil h)
      | succ m ih =>
        have a : Over (Safe 0) [0] := by
          intro i h
          rw [List.mem_singleton.mp h]
          decide
        exact a.join ih
    exact iff_of_false (live (.inl rfl) (s (n+1)) (by simp [zeros,Action.rep]))
      (Nat.succ_ne_zero _)

theorem selected (r : Bank) (m : Nat) :
    (∃t,line source (binary r (board (!·) [(id,m)])) t=[]) ↔
      (if r.low then m else r.units)=0 := by
  rw [halt]
  cases e : r.low <;> simp [count,sum,amount,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ports.Test
