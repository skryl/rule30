import Rule30.BobbinLogicRelease
import Rule30.BobbinLogicBank

/-! A configurable number of real additions followed by a transfer of
the result into the next five-rule program. The common outer timing
words and the successor prefix never inspect either operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open Action (act below)
open Drift (Sends flat)
set_option Elab.async false

def total (r m n : Nat) := m + n + 6*r + 2

theorem separate (r m n : Nat) :
    Sends (clock r ++ stop false) (pair m n) (clock r ++ leave false)
      (ticks 0 (m + 3*r + 1) ++ ticks 2 (n + 3*r + 1)) :=
  (continued r m n).thenRun (finish false ..)

theorem combine (r m n : Nat) :
    Sends (clock r ++ stop true) (pair m n) (clock r ++ leave true)
      (ticks 2 (total r m n)) := by
  have h := (continued r m n).thenRun (finish true ..)
  rw [show first true = 2 by rfl,←ticks_add] at h
  rw [show total r m n = (m + 3*r + 1) + (n + 3*r + 1) by unfold total; omega]
  exact h

def sourcePath (r : Nat) (p : Digit) := clock r ++ stop true ++ [p]
def exitPath (r : Nat) (p : Digit) := clock r ++ leave true ++ [p]

def offer (r : Nat) (p : Digit) (z : Tape) (m n : Nat) :=
  load (sourcePath r p) (exitPath r p) z (pair m n)

theorem transfer (r : Nat) (p : Digit) (z : Tape) (m n : Nat) :
    turns (offer r p z m n) (6*r + 49) = ⟨4,z ++ ticks (p+1) (total r m n)⟩ := by
  have h : Sends [p] [2] [p] [p+1] := by apply sound; decide +revert
  have v := loaded ((combine r m n).thenRun (copies h _)) z
  rw [List.length_append,List.length_append,clock_size,show (stop true).length=48 by rfl,
    List.length_singleton,Nat.add_assoc] at v
  exact v

theorem stages (r k : Nat) (e : k ≤ r) (p : Digit) (z : Tape) (m n : Nat) :
    turns (offer r p z m n) (6*k) =
      ⟨4,below (front (sourcePath r p) z) (flat (6*k)) ++
        pair (m+3*k) (n+3*k) ++ below (rear (exitPath r p)) (clock k)⟩ := by
  simpa only [offer,load,sourcePath,exitPath,List.append_assoc] using
    checkpoint r k e (s:=stop true ++ [p]) (t:=leave true ++ [p]) (continued k m n) z

theorem budget (r : Nat) (p : Digit) (z : Tape) (m n : Nat) :
    (offer r p z m n).ones.length ≤ 120*(3*r+25)^3 + 30*z.length + m+n+301 := by
  have a : (sourcePath r p).length = 6*r+49 := by
    rw [sourcePath,List.length_append,List.length_append,clock_size]
    rfl
  have b : (exitPath r p).length = 6*r+49 := by
    rw [exitPath,List.length_append,List.length_append,clock_size]
    rfl
  have w := cost _ _ z (a.trans b.symm)
  rw [a,show (6*r+49+1)/2 = 3*r+25 by omega,Drift.price,if_neg (by omega)] at w
  change (front _ _ ++ pair _ _ ++ rear _).length ≤ _
  rw [List.length_append,List.length_append,pair_size]
  omega

theorem separate_run (r m n : Nat) (z : Tape) :
    turns (load (clock r ++ stop false) (clock r ++ leave false) z (pair m n)) (6*r + 44) =
      ⟨4,z ++ (ticks 0 (m + 3*r + 1) ++ ticks 2 (n + 3*r + 1))⟩ := by
  have h := loaded (separate r m n) z
  rw [List.length_append,clock_size] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
