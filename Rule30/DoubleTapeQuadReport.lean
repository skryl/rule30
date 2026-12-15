import Rule30.DoubleTapeSealEnd
import Rule30.DoubleTapeQuad

/-! A fixed delimiter after the last arbitrary four-state payload. Take
one last empty-payload pass to project the output to the two trit phases. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Report
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false

abbrev alarm := Seal.alarm

def code := 35345534700744577502213438839086379868017939455986041328639311426754305015976179137025

theorem checked : Seal.check exitCodes code=true ∧ Seal.Valid code := by decide +kernel

def result (q : State) : State := if q=0 then 0 else 1
def closing := table result
def load (p : Stream) (i : Nat) : Nat → Row
  | 0 => closing.make Seal.stop
  | k+1 => (p i).make (load p (i+1) k)

def lower (p : Stream) (n i : Nat) := load p i (n-i)
def word (p : Stream) (n : Nat) (q : State) : Row := fun j =>
  if j< -2 then lower p n 0 (j+2) else Quad.select (seed 3) q j
def time (p : Stream) (n : Nat) := Stream.clock p n+3330
def fits (p : Stream) (n : Nat) := ∀ i<n, (p i).period≤9292

variable {x y : Row} {v : Loop} {p : Stream} {i n t : Nat} {q : State}

theorem no_open (h : alarm.fires x) (f : Down (run x t) (v.make y)) (le : t≤9292) :
    False := Seal.away h (Seal.fixed f exit_safe checked.1 rfl) checked.2 le

theorem down (p : Stream) (n : Nat) (q : State) : Down (word p n q) (lower p n 0) := by
  intro j hi
  rw [shift,word,if_pos (by omega),show j+ -2+2=j by omega]

theorem lower_next (lt : i<n) : lower p n i=(p i).make (lower p n (i+1)) := by
  rw [lower,lower,show n-i=n-(i+1)+1 by omega,load]

theorem here (p : Stream) (n : Nat) (q : State) : Mode (word p n q) q :=
  ((seed_ready 3).select q).copy fun _ _ => if_neg (by omega)

def bit (q : State) : Three.State := if q=0 then 0 else 1

theorem project (h : Mode x (result q)) : Three.Mode x (bit q) := by
  unfold result at h
  unfold bit
  split at h
  · rename_i e
    rw [if_pos e]
    exact ⟨h.now,h.later⟩
  rename_i e
  rw [if_neg e]
  exact ⟨h.now,h.later⟩

theorem finish (h : Down x (lower p n n)) (b : Mode x q) :
    Three.Down (run x 3330) Seal.stop ∧ Three.Mode (run x 3330) (bit q) := by
  rw [lower,Nat.sub_self,load] at h
  have a := transfer (f:=result) h b
  exact ⟨a.1,project a.2⟩

theorem final (h : Down x (lower p n n)) (b : Mode x q) (t : Nat) :
    alarm.fires (run x t) ↔ t=3330 ∧ q=0 := by
  obtain ⟨a,e⟩ := finish h b
  rw [alarm,Seal.start a e (by decide)]
  simp [bit]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Report
