import Rule30.CopperLoomDecision

/-! One independent length measurement per depth word. The placement uses actual record counts. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

open ForwardLoom.Bobbin.Fifo.Depth (tree lift liftOne)

theorem sizes (w : List Bool) : (lift w).length=w.length+5*w.count true ∧
    (lift w).count true=5*w.count true := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [show lift (b::w)=liftOne b++lift w from rfl,List.length_append,List.count_append]
    cases b <;> simp [liftOne,List.count_cons] <;> omega

theorem length (n : Nat) :
    (tree n).length+1=5^(n+1) ∧ 4*((tree n).length+1)=5*(tree n).count true := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [tree,(sizes _).1,(sizes _).2,Nat.pow_succ]
    omega

theorem lengthening {n m : Nat} (g : n<m) :
    (tree n).length<(tree m).length := by
  induction m with
  | zero => omega
  | succ m ih =>
    have r : (tree m).length<(tree (m+1)).length := by
      have t := (length m).2
      rw [tree,(sizes _).1]
      omega
    by_cases b : n=m
    · rw [b];exact r
    exact Nat.lt_trans (ih (by omega)) r

theorem positive (i : Nat) : 0<depth i := by unfold depth station;omega

theorem increasing {i j : Nat} (e : i<j) : depth i<depth j := by
  have h := lengthening (n:=2*i) (m:=2*j) (by omega)
  unfold depth station;omega

theorem sameDepth (i j : Nat) : depth i=depth j ↔ i=j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with a|a|a
    · have c := increasing a;omega
    · exact a
    have c := increasing a;omega
  rintro rfl;rfl

theorem later {i j : Nat} (e : i<j) : deadline (depth i)<deadline (depth j) := by
  have h := increasing e
  unfold deadline;omega

end Rule30.Copper.Loom
