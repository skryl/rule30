import Rule30.DoubleRelayBobbinTrackQuietPatch

/-! The table is fixed. Only a finite input patch varies. Losses count
arbitrarily many retries of individual bits, and the alarm may monitor
an arbitrary unbounded set of complete window starts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Unbounded (keep : Nat → Prop) := ∀n,∃k,n≤k ∧ keep k
def Alarm (p : CTS.Program) (x : Row) (loss : Nat → Nat) (keep : Nat → Prop) :=
  ∃z,Left x z ∧ ∃k,keep k ∧ Dark (signal p (size z) x loss) k
def Snapshot (p : CTS.Program) (x : Row) (keep : Nat → Prop) (retry : Nat → Nat) :=
  ∃z,Left x z ∧ ∃k,keep k ∧ Clear p (size z) x k (retry k)

variable {P w : Word} {keep : Nat → Prop}

theorem retained (hP : P≠[]) (a : Approaches P w) (u : Unbounded keep) :
    (∃k,keep k ∧ Dark (stream P w) k) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨k,_,d⟩
    exact ⟨k+9,soon hP d⟩
  intro g
  obtain ⟨j,_,h⟩ := (missed hP a 0).mpr g
  obtain ⟨k,l,b⟩ := u j
  have e := permanent hP a (soon hP h)
  exact ⟨k,b,fun i _ => e (k+i) (by omega)⟩

theorem alarm (hP : P≠[]) (a : Approaches P w) (loss : Nat → Nat) (u : Unbounded keep) :
    Alarm (Shape.table P) (board (Weave.input w)) loss keep ↔
      Weave.Stops (machine P).compile (false,w) := by
  rw [←retained hP a u]
  constructor
  · rintro ⟨z,l,k,e,t⟩
    rw [size_from_edge l,agrees] at t
    exact ⟨k,e,t⟩
  rintro ⟨k,e,t⟩
  refine ⟨_,left _,k,e,?_⟩
  rw [size_from_edge (left (Weave.input w)),agrees]
  exact t

theorem snapshot (hP : P≠[]) (a : Approaches P w) (u : Unbounded keep) (r : Nat → Nat) :
    Snapshot (Shape.table P) (board (Weave.input w)) keep r ↔
      Weave.Stops (machine P).compile (false,w) := by
  rw [←retained hP a u]
  constructor
  · rintro ⟨z,l,k,e,t⟩
    rw [size_from_edge l,clear] at t
    exact ⟨k,e,t⟩
  rintro ⟨k,e,t⟩
  refine ⟨_,left _,k,e,?_⟩
  rw [size_from_edge (left (Weave.input w)),clear]
  exact t

end Rule30.DoubleRelay.Bobbin.Track.Quiet

namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
set_option Elab.async false
variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
  {keep : Nat → Prop}

theorem quiet (loss : Nat → Nat) (u : Quiet.Unbounded keep) :
    Quiet.Alarm source (Quiet.board (input p s)) loss keep ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Quiet.alarm nonempty (approaches p s) loss u).trans (correct p s)

theorem snapshot (u : Quiet.Unbounded keep) (r : Nat → Nat) :
    Quiet.Snapshot source (Quiet.board (input p s)) keep r ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Quiet.snapshot nonempty (approaches p s) u r).trans (correct p s)

end Rule30.DoubleRelay.Bobbin.Track.Fixed

namespace Rule30.DoubleRelay.Bobbin.Script
open Track
set_option Elab.async false
variable {n : Nat} (p : Table n) (s : State n) {keep : Nat → Prop}

theorem quiet (loss : Nat → Nat) (u : Quiet.Unbounded keep) :
    Quiet.Alarm source (Quiet.board (input p s)) loss keep ↔ Halts (Two.step p) (Two.stopped p) s :=
  (Quiet.alarm (List.length_pos_iff.mp (alphabet.program_pos machine)) (approaches p s) loss u).trans
    (fixed p s)

theorem snapshot (u : Quiet.Unbounded keep) (r : Nat → Nat) :
    Quiet.Snapshot source (Quiet.board (input p s)) keep r ↔ Halts (Two.step p) (Two.stopped p) s :=
  (Quiet.snapshot (List.length_pos_iff.mp (alphabet.program_pos machine)) (approaches p s) u r).trans
    (fixed p s)

end Rule30.DoubleRelay.Bobbin.Script
