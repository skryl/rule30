import Rule30.CouplerStripeSwitchTripleNext
import Rule30.CouplerStripeSwitchTripleReach

/-! Single run combining repeated full truth tables, the next
selected operation and unbounded propagation of the selection. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Tower (span Changes)

def Round (m : Input) (n : Nat) :=
  let x := field m
  let t := 296+14*n
  let u := 300+14*n
  (∀q : Bool,∃v,(v=t ∨ v=u) ∧ Contact m v q ∧
    ray x (v+1) 283=instruction m q) ∧
  (pair x u 281=invert (pair x (299+14*n) 279)) ∧
  ray x (t+2) 285=evaluate (before m) (ray x (t+1) 285) ∧
  ray x (u+2) 285=evaluate (after m) (ray x (u+1) 285) ∧
  (keeps (before m) ↔ ¬keeps (after m)) ∧
  ray x (t+2) 285=(!(A m || B m)) ∧ ray x (u+2) 285=(!(A m || B m))

theorem recurrent (m : Input) (n : Nat) : Round m n :=
  ⟨both m n,delivered m n,(acts m n).1,(acts m n).2.1,(acts m n).2.2,restored m n⟩

theorem programs (p q : Bool × Bool) (z : p≠q) :
    ∃m n : Input,code m=p ∧ code n=q ∧
      (∀r,Round m r ∧ Round n r) ∧ port m≠port n ∧
      ∀k,0<k → ∀s t,start m k≤s → start n k≤t →
        Changes (field m) (field n) (tap m k) (tap n k) s t 0 (2*span k) := by
  obtain ⟨m,a⟩ := all p
  obtain ⟨n,b⟩ := all q
  have v : code m≠code n := by rwa [a,b]
  exact ⟨m,n,a,b,fun r => ⟨recurrent m r,recurrent n r⟩,
    fun e => v ((choices m n).mpr e),fun _ u _ _ c d => split v u c d⟩

end Rule30.WriteChain.Switch.Triple
