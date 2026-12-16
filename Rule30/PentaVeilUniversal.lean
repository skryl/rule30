import Rule30.PentaVeilPatch
import Rule30.PentaPulse

/-! An external observer with a single time-dependent position.
For the fixed five-rule universal program it starts at zero and
uses one rule at every visit. Only the compiled finite placement
is input dependent. -/
namespace Rule30.Penta.Veil
open Rotor.Front.Pair.Compass (Chime.device)
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def booked (k : Nat) := (List.range (k+1)).any fun j => decide (Pulse.tick j=k)
def report (q : Panel) (x : Row) (t : Nat) :=
  decide (t%8 ≠ 0) && booked (cursor t) && head q x t
def visit (q : Panel) (x : Row) (i : Nat) := Boot.walk Pulse.source q x i
def detects (q : Panel) (x : Row) := ∃ i, report q x (visit q x i)=true

theorem booked_iff (k : Nat) : booked k=true ↔ ∃ j,Pulse.tick j=k := by
  simp only [booked,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,a⟩
    exact ⟨j,a⟩
  rintro ⟨j,rfl⟩
  exact ⟨j,Nat.lt_succ_of_le (Pulse.tick_bound j),rfl⟩

variable (p : Two.CM.Table) (s : Two.CM.State) (q : Panel)
local notation "W" => Pulse.input p s
local notation "X" => Boot.board q W

theorem test (k : Nat) :
    report q X (visit q X ((W).length+k))=true ↔
      (∃ j,Pulse.tick j=k) ∧ (line Pulse.source W k).head?=some true := by
  obtain ⟨a,b,c⟩ := Boot.observe Pulse.source q W k (Pulse.live p s k)
  simp only [report,visit,Bool.and_eq_true,decide_eq_true_eq,a,b,c,booked_iff,true_and]
  cases (line Pulse.source W k).head? with
  | none => simp
  | some d => simp [a]

theorem silence (i : Nat) (l : i<(W).length) :
    report q X (visit q X i)=false := by
  simp [report,visit,Boot.seek_step Pulse.source q W i l,Boot.quiet]

theorem live : detects q X ↔ Two.CM.Terminates p s := by
  rw [detects,←Pulse.terminates]
  constructor
  · rintro ⟨i,h⟩
    by_cases a : i<(W).length
    · rw [silence p s q i a] at h
      contradiction
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
    obtain ⟨⟨j,rfl⟩,u⟩ := (test p s q k).mp h
    exact ⟨j,u⟩
  rintro ⟨j,u⟩
  exact ⟨_,(test p s q _).mpr ⟨⟨j,rfl⟩,u⟩⟩

theorem permanent :
    (∃ i, ∀ j, i≤j →
      report q X (visit q X ((W).length+Pulse.tick j))=true) ↔
      Two.CM.Terminates p s := by
  rw [←Pulse.permanent]
  refine exists_congr fun i => forall_congr' fun j => ?_
  rw [test,and_iff_right (show ∃ r,Pulse.tick r=Pulse.tick j from ⟨j,rfl⟩)]

theorem universal (d : List Bool) :
    detects (Rotor.Front.Pair.Compass.Chime.device d) ((Boot.code d).row W) ↔
    Two.CM.Terminates p s := by
  rw [Boot.raw,live]

theorem fixed :
    detects (Rotor.Front.Pair.Compass.Chime.device [false])
      ((Boot.code [false]).row W) ↔ Two.CM.Terminates p s :=
  universal p s [false]

end Rule30.Penta.Veil
