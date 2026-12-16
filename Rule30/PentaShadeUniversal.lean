import Rule30.PentaShadePatch

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

open Veil (cursor booked booked_iff)
def report (q : Panel) (x : Row) (t : Nat) :=
  decide (t%8 ≠ 0) && booked (cursor t) && read q x t
def visit (q : Panel) (x : Row) (i : Nat) := walk Pulse.source q x i
def detects (q : Panel) (x : Row) := ∃ i, report q x (visit q x i)=true

variable (p : Two.CM.Table) (s : Two.CM.State) (q : Panel) (z : Word)
local notation "W" => Pulse.input p s
local notation "X" => row q W z

theorem test (k : Nat) :
    report q X (visit q X ((W).length+k))=true ↔
      (∃ j,Pulse.tick j=k) ∧ (line Pulse.source W k).head?=some true := by
  obtain ⟨a,b,c⟩ := observe Pulse.source q W z k (Pulse.live p s k)
  simp only [report,visit,Bool.and_eq_true,decide_eq_true_eq,a,b,c,booked_iff,true_and]
  cases (line Pulse.source W k).head? with
  | none => simp
  | some d => simp [a]

theorem silence (i : Nat) (l : i<(W).length) :
    report q X (visit q X i)=false := by
  simp [report,visit,seek_step Pulse.source q W z i l,Veil.Boot.quiet]

theorem live : detects q X ↔ Two.CM.Terminates p s := by
  rw [detects,←Pulse.terminates]
  constructor
  · rintro ⟨i,h⟩
    by_cases a : i<(W).length
    · rw [silence p s q z i a] at h
      contradiction
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
    obtain ⟨⟨j,rfl⟩,u⟩ := (test p s q z k).mp h
    exact ⟨j,u⟩
  rintro ⟨j,u⟩
  exact ⟨_,(test p s q z _).mpr ⟨⟨j,rfl⟩,u⟩⟩

theorem permanent :
    (∃ i, ∀ j, i≤j →
      report q X (visit q X ((W).length+Pulse.tick j))=true) ↔
      Two.CM.Terminates p s := by
  rw [←Pulse.permanent]
  refine exists_congr fun i => forall_congr' fun j => ?_
  rw [test,and_iff_right (show ∃ r,Pulse.tick r=Pulse.tick j from ⟨j,rfl⟩)]

theorem universal (d : List Bool) :
    detects (Rotor.Front.Pair.Compass.Chime.device d) ((code d z).row W) ↔
    Two.CM.Terminates p s := by
  rw [compile,live]

theorem fixed :
    detects (Rotor.Front.Pair.Compass.Chime.device [false])
      ((code [false] z).row W) ↔ Two.CM.Terminates p s :=
  universal p s z [false]

end Rule30.Penta.Shade
