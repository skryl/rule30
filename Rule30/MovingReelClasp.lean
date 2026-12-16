import Rule30.MovingReelNeedleReload

/-!
A first active slot selects the disposition of the stream.
A high winner sets the marker. Thereafter every low symbol is
a real challenge but the alarm stays silent. A low winner
produces a first local report, regardless of the remaining symbols.
-/
namespace Rule30.MovingReel.Clasp
open Ballot (seed Code Pins Marked clear)
open Gauge (heard)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)

def First (u : Code) (k : Nat) (b : Bool) :=
  ∃v,u=List.replicate k none++some b::v

def pin (z : Row) (i : Nat) := run z (143*i+132) 3

variable {z : Row} {u v : Code} {k : Nat} {b : Bool}

theorem First.report (f : First u k b) (v : Code) :
    let y := seed (u++v)
    (run y (143*k)) 9=false ∧ Pins (run y (143*k)) (some b) ∧
      heard y (143*k+163) (b=false) := by
  obtain ⟨w,rfl⟩ := f
  rw [List.append_assoc,List.cons_append]
  exact Ballot.result ..

theorem First.pass (f : First u k true) (v : Code) :
    Marked (run (seed (u++v)) (143*u.length)) (seed v) := by
  obtain ⟨w,rfl⟩ := f
  rw [List.length_append,List.length_replicate,List.length_cons,List.append_assoc,
    List.cons_append,Nat.mul_add,Nat.mul_succ,Nat.add_comm (143*w.length),
    run_add,(Ballot.reach ..).1,run_add]
  exact (Ballot.set (clear _)).visit

theorem base : seed [none]=seed [] := by
  apply Sand.back (r:=5) (k:=143)
  · intro j l
    exact (clear _ j (by omega)).trans (clear _ j (by omega)).symm
  exact (Ballot.blank (clear [])).trans Gauge.blankReturn.symm

theorem silentPins (f : Marked z (seed [])) (i : Nat) : pin z i=false := by
  induction i generalizing z with
  | zero =>
    rw [←base] at f
    exact (Ballot.Marked.read (b:=none) f).2
  | succ i ih =>
    rw [←base] at f
    rw [pin,Nat.mul_succ,Nat.add_comm (143*i),Nat.add_assoc,run_add]
    exact ih f.next.1

theorem data (w : Word) (f : Marked z (seed (w.map some))) (i : Nat) :
    pin z i=true ↔ w[i]?=some true := by
  induction w generalizing i z with
  | nil => simp [silentPins f]
  | cons x w ih =>
    rw [List.map_cons] at f
    cases i with
    | zero =>
      have h : pin z 0=x := (Ballot.Marked.read (b:=some x) f).2
      simp [h]
    | succ i =>
      rw [pin,Nat.mul_succ,Nat.add_comm (143*i),Nat.add_assoc,run_add,
        List.getElem?_cons_succ]
      exact ih f.next.1 _

end Rule30.MovingReel.Clasp
