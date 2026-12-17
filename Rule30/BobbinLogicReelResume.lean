import Rule30.BobbinLogicReelSource

/-! Any intermediate pair can supply any two counter values to the
remaining rounds. All controller descendants are held fixed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open Action (act below)
open Drift (Sends flat)
set_option Elab.async false

theorem rest {s t u v w x : Tape} (h : Sends (s ++ t) u (v ++ w) x) (e : s.length = v.length) :
    Sends t (below u s) w x := by
  have a := leading h.1 e
  rw [Sends,Action.extend,a,Action.below.append] at h
  exact ⟨List.append_cancel_left h.1,h.2⟩

def leftAt (k j : Nat) (w : Tape) :=
  below (front (sourcePath (k+j) 2) (steer w)) (flat (6*k))
def rightAt (k j : Nat) :=
  below (rear (exitPath (k+j) 2)) (clock k)
def stage (k j m n : Nat) (w : Tape) :=
  State.mk 4 (leftAt k j w ++ pair m n ++ rightAt k j)

theorem left_ok (k j : Nat) (w : Tape) :
    Sends (flat (6*j+49)) (leftAt k j w) (sourcePath j 2) (steer w) := by
  have e : sourcePath (k+j) 2 = clock k ++ sourcePath j 2 := by
    simp only [sourcePath,clock,Action.rep.add,List.append_assoc]
  have h := front_ok (sourcePath (k+j) 2) (steer w)
  rw [show (sourcePath (k+j) 2).length = 6*k+(6*j+49) by
    rw [sourcePath,List.length_append,List.length_append,clock_size,Nat.mul_add]; rfl,
    Drift.flat.add,e] at h
  rw [leftAt,e]
  exact rest h (by rw [flat,List.length_replicate,clock_size])

theorem right_ok (k j : Nat) : Sends (exitPath j 2) (rightAt k j) (flat (6*j+49)) [] := by
  have e : exitPath (k+j) 2 = clock k ++ exitPath j 2 := by
    simp only [exitPath,clock,Action.rep.add,List.append_assoc]
  have h := rear_ok (exitPath (k+j) 2)
  rw [show (exitPath (k+j) 2).length = 6*k+(6*j+49) by
    rw [exitPath,List.length_append,List.length_append,clock_size,Nat.mul_add]; rfl,
    Drift.flat.add,e] at h
  rw [rightAt,e]
  exact rest h (by rw [flat,List.length_replicate,clock_size])

theorem resume (k j m n : Nat) (w : Tape) :
    turns (stage k j m n w) (6*j+50) = ⟨phase (total j m n),w⟩ := by
  have d : Sends [2] [2] [2] [3] := by apply sound; decide +kernel
  have e := (combine j m n).thenRun (copies d _)
  have h := ((left_ok k j w).join e).join (right_ok k j)
  rw [List.append_nil] at h
  have a : turns (stage k j m n w) (6*j+49) = ⟨4,steer w ++ ticks 3 (total j m n)⟩ := by
    rw [stage,Spool.held h.1,←Drift.flat,h.2]
  have b := readout j m n w
  rw [show 6*j+50 = 6*j+49+1 by omega,turns,transfer] at b
  rw [show 6*j+50 = 6*j+49+1 by omega,turns,a]
  exact b

theorem verdictAt (k j m n : Nat) (f : Digit → Bool) :
    drains (stage k j m n (mask (index f))) ↔ f (phase (total j m n)) = true := by
  rw [Depth.drop _ (6*j+50+6),turns.add,resume]
  exact (select f _).verdict

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
