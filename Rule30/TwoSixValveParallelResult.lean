import Rule30.TwoSixValveParallelReplay

/-!
A nearest-neighbor return detector suffices for every acceptance
on every finite prefix of the learned moving-probe observer.
The paths and the observation apparatus remain external.
-/
namespace Rule30.Two.Six.Valve.Learn.Parallel
open Ray.Field (Board)
open Track (Machine)
open Track.Fleet (Journey)
open Log (address)
open Rail (arity program source)
open Loader (complete encoder)

variable {m : Nat}

def Fired (s : Board) (A : Machine m) :=
  ∃ xs p r, Journey s A.port (A.port.width+3)
      (address (Ray.ROM.length m) A.first) (address (Ray.ROM.length m) (A.first-(m+2))) xs ∧
    Jobs s p A.port.width A.port.now xs ∧ Reads s r xs ∧
    (∀ j, Mux.Walk.UnitSpeed (p j)) ∧ (∀ j, Mux.Walk.UnitSpeed (r j)) ∧
    Pipe.live s (r ⟨6,by decide⟩ A.port.now) A.port.now=true

def monitor (s : Board) (w : List Bool) (m n : Nat) :=
  ∃ u, Track.Run s w (program w m) (source w m) (n+1) u ∧ Fired s u

def event (x : Row) (n : Nat) :=
  ∃ k, complete (Loader.incoming x k)=true ∧
    monitor ⟨x,16+k⟩ (Loader.incoming x k) (arity (Loader.incoming x k)) n

theorem raw : event=Learn.event := by
  funext x n
  simp only [event,Learn.event,monitor,Learn.monitor,Fired,Learn.Fired,replay]

theorem visible (P : Ray.Table m) (c : Ray.State m) (n : Nat) :
    event (encoder.row (Log.input P c)) n ↔
      Two.stopped P (iterateSource (Two.step P) c (n+1)) := by
  rw [raw,Learn.visible]

theorem physical_iff (P : Ray.Table m) (c : Ray.State m) :
    Halts (Two.step P) (Two.stopped P) c ↔ ∃ n, event (encoder.row (Log.input P c)) n := by
  rw [raw,Learn.physical_iff]

end Rule30.Two.Six.Valve.Learn.Parallel
