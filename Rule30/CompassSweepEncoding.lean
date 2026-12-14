import Rule30.CompassSweepWitness

/-!
The same finite-patch compiler and complete-row decoder as Chime.
Only the moving observer changes. It uses the header and trial
time to recognize the unique trace of the next command.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (Words state)
open Pulse (Word)
open Chime (code input decode radius)
open Ruler (frame)

abbrev device (data : Word) : Panel := Chime.device data
abbrev clocked (k : Nat) (x : Row) : Panel := Chime.clocked k x

def trace (k : Nat) (x : Row) := (clocked k x).trace x
def returns (k : Nat) (x : Row) := (clocked k x).returns x

theorem widthAt (n m : Nat) (data : Word) :
    radius (label n m) data=radius n data+2*(device data).elapsed n m := by
  have a := ((device data).reaches n m).2.1
  have v := Nat.mul_le_mul_left (device data).P a
  rw [radius,radius,Chime.tick,Chime.tick,Panel.elapsed,Nat.mul_sub]
  unfold device at v ⊢
  omega

theorem recognizes (n : Nat) (data : Word) :
    let q := device data
    let x := q.row n
    (∀ t, trace data.length x t=if t=q.time n then some (path n) else none) ∧
      (∀ m t, returns data.length x m t ↔ t=q.elapsed n m) := by
  dsimp only [clocked,Chime.clocked,device,trace,returns]
  rw [Chime.retained]
  exact ⟨(device data).exactTrace _,(device data).exactReturns _⟩

theorem loop (u : Words) (data : Word) (m : Nat) :
    let x := code.row (input u data)
    let q := device data
    let t := q.elapsed u.rank m
    let y := frame x t
    let v := iterateSource next u m
    m≤t ∧ (∀ d, returns data.length x m d ↔ d=t) ∧ y=q.row v.rank ∧
      decode data.length (radius u.rank data+2*t) y=(v,data) ∧
      (∀ d, trace data.length y d=if d=q.time v.rank then some (path v.rank) else none) ∧
      frame y (q.time v.rank)=q.row (next v).rank := by
  let q : Panel := device data
  obtain ⟨a,_,b⟩ := q.reaches u.rank m
  dsimp only
  rw [Chime.prepare,b,serial,Gray.rankAt,←widthAt,advance,Gray.rankAt]
  exact ⟨a,(recognizes _ _).2 m,rfl,Chime.read _ _ (Nat.le_refl _),
    (recognizes _ _).1,q.done _⟩

theorem fixed (u : Words) (m t : Nat) :
    let q := device []
    let x := code.row (input u [])
    q.returns x m t ↔ t=q.elapsed u.rank m := by
  rw [Chime.prepare]
  exact (device []).exactReturns _ _ _

end Rule30.Rotor.Front.Pair.Compass.Sweep
