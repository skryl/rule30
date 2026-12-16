import Rule30.CompassQueueFlareDriftCrossFoldReduce

/-! Every regeneration and the precise command at which only the generated one is left. The number of commands up to the singleton can depend on all input bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Rule30.CyclicScan

def cost : Nat → Nat → Nat
  | 0, _ => 0
  | k+1,n => span (k+1) n + cost k n
def endAt (k : Nat) (w : Word) := (tape k w).length + cost k (weight w) + (16+3*weight w)
def later : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | i+1,k,n => span (k+i+1) n+later i k n

theorem collection (i k n : Nat) :
    Transit (Scan.low (layer (k+i) n)) (later i k n) (Scan.low (layer k n)) := by
  induction i with
  | zero => exact Transit.refl _
  | succ i ih => exact (again (k+i) n).done.trans ih

theorem generation (i k : Nat) (w : Word) :
    Transit (Scan.low (tape (k+i) w)) ((tape (k+i) w).length+later i k (weight w))
      (Scan.low (layer k (weight w))) :=
  (first (k+i) w).done.trans (collection i k (weight w))

theorem descend (k n : Nat) :
    Transit (Scan.low (layer k n)) (cost k n) (Scan.low (layer 0 n)) := by
  induction k with
  | zero => exact Transit.refl _
  | succ k ih => exact (again k n).done.trans ih

theorem reduced (k : Nat) (w : Word) :
    Transit (Scan.low (tape k w)) (endAt k w) (lone (phase w)) :=
  ((first k w).done.trans (descend k (weight w))).trans (phaseRun w)

theorem evenStop (k : Nat) (h : phase w=false) :
    First (event (tape k w)) (endAt k w+2) := by
  have a := reduced k w
  rw [h] at a
  exact (a.trans death).first rfl

theorem oddForever (k : Nat) (h : phase w=true) :
    ∀ j, ¬event (tape k w) j := by
  have a := reduced k w
  rw [h] at a
  exact a.always life

theorem stops (k : Nat) (w : Word) : empty (tape k w) ↔ phase w=false := by
  cases h : phase w
  · exact iff_of_true ⟨_,(evenStop k h).1⟩ rfl
  exact iff_of_false (fun ⟨j,b⟩ => oddForever k h j b) (by decide)

theorem size (k n : Nat) :
    cost k n+18=6*width k+2*n*k := by
  induction k with
  | zero => simp [cost,width]
  | succ k ih =>
    rw [cost,stepSize,scale,Nat.mul_succ]
    omega

theorem index (k : Nat) (w : Word) :
    endAt k w+2=12*width k+2*w.length+(2*k+3)*weight w := by
  have f := size k (weight w)
  rw [endAt,length,Nat.add_mul,show 2*k*weight w=2*weight w*k by
    rw [Nat.mul_assoc,Nat.mul_comm k,Nat.mul_assoc]]
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Fold
