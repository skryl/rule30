import Rule30.CopperLoomDepth

/-! A detector for Bobbin's even-depth equality families. The masks compare the lengths directly, without simulating the entire Bobbin tape. -/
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

variable {x : Row}

theorem sensed (i j : Nat) (h : ∀z<base (max (depth i) (depth j))+43,x z=field i j z) :
    (i=j ↔ fires x) ∧ (i=j → Hit (trace x 2) (deadline (depth i))) ∧
    (i≠j → Quiet (trace x 2)) := by
  have p : inputs x (depth i) (depth j) := fun z l => h z (by unfold base at *;omega)
  have c := correct p (positive i) (positive j)
  simpa only [sameDepth,ne_eq] using c

theorem wired (i j : Nat) (h : ∀z<base (max (depth i) (depth j))+43,x z=field i j z) :
    (Depth.stops (Depth.blocks (Depth.tree (2*i))++Depth.blocks (Depth.tree (2*j))) ↔ fires x) ∧
    (Depth.stops (load (Depth.bitPrefix i++Depth.bitSuffix j)) ↔ fires x) := by
  rw [Depth.eqRaw,Depth.eqBits]
  exact ⟨(sensed i j h).1,(sensed i j h).1⟩

theorem exact (i j : Nat) :
    (Depth.stops (load (Depth.bitPrefix i++Depth.bitSuffix j)) ↔ fires (field i j)) ∧
    (i=j → First (double (trace (field i j) 2)) (deadline (depth i))) ∧
    (i≠j → ∀t,¬double (trace (field i j) 2) t) := by
  have s := sensed (x:=field i j) i j (fun _ _ => rfl)
  exact ⟨(wired i j (fun _ _ => rfl)).2,fun e => (s.2.1 e).first,
    fun e => (s.2.2 e).absent⟩

theorem pin (i j : Nat) (h : ∀z<base (max (depth i) (depth j))+43,x z=field i j z) :
    let k := min (depth i) (depth j)
    (run x 10 (contact k)=true ↔ Depth.stops (load (Depth.bitPrefix i++Depth.bitSuffix j))) ∧
    ((∃t,double (column x k true) t) ↔ ¬Depth.stops (load (Depth.bitPrefix i++Depth.bitSuffix j))) := by
  rw [(wired i j h).2]
  exact causal (fun z l => h z (by unfold base at *;omega) : inputs x (depth i) (depth j))
    (positive i) (positive j)

end Rule30.Copper.Loom
