import Rule30.BobbinLogicTailPrimeEpochForkCounter
import Rule30.BobbinLogicTailPrimeEpochForkAddress

/-!
Determine all three actual digit positions and expose a single
fixed observation for each bit. The computed pulse on the third
digit, including both controls and the destination, can be read
independently of which physical address was selected.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Bank
open Registers

structure Visit (x : Row) (c d e : Bool) : Prop where
  display : Displays x c d e
  positions : slot x 0=9 ∧ slot x 1=↑(address c) ∧ slot x 2=↑(far c)
  data : x (slot x 1)=d ∧ x (slot x 2)=e
  same : x 65=c ∧ x 121=d ∧ x 6198=e ∧ x 6331=(e ^^ (c && d))
  writes : x (slot x 2-1)=false ∧ x (slot x 2-2)=(c && d) ∧
    ray x 1 (slot x 2)=(e ^^ (c && d))
  next : ray x 6 (slot x 1)=(!d) ∧ ray x 6 (slot x 2)=(e ^^ d)
  later : ∀i,slot x i<slot x (i+1)

variable {x : Row} {c d e : Bool}

theorem fixed (h : Displays x c d e) :
    x 65=c ∧ x 121=d ∧ x 6198=e ∧ x 6331=(e ^^ (c && d)) := by
  obtain ⟨a,b,f,g,_⟩ := ports
  have q := h 170
  have r := h 204
  have s := h 240
  have t := h 120
  rw [a] at q
  rw [b] at r
  rw [f] at s
  rw [g] at t
  change x 65=_ at q
  change x 121=_ at r
  change x 6198=_ at s
  change x 6331=_ at t
  rw [q,r,s,t]
  cases c <;> cases d <;> cases e <;> decide

theorem visit (h : Holds x width (word c d e)) : Visit x c d e := by
  obtain ⟨a,b,f,_⟩ := (low h).locate
  have q := carry h
  have s := carry (tick h)
  refine ⟨display h,⟨a,b,f⟩,?_,fixed (display h),?_,?_,(seed (low h).restart).next⟩
  · rw [b,f];exact ⟨q.1,q.2.1⟩
  · rw [f];exact q.2.2
  rw [b,f];exact ⟨s.1,s.2.1⟩

def count (d e : Bool) : Nat → Bool × Bool
  | 0 => (d,e)
  | k+1 =>
    let w := count d e k
    (!w.1,w.2 ^^ w.1)

theorem states (h : Holds x width (word c d e)) (k : Nat) :
    Holds (ray x (6*k)) width (word c (count d e k).1 (count d e k).2) := by
  induction k with
  | zero => rw [Nat.mul_zero,Transit.Wake.start];exact h
  | succ k ih => rw [Nat.mul_succ,Carrier.add,count];exact tick ih

theorem bank (h : Holds x 122 (state c d)) :
    ∃e,∀k,Visit (ray x (delay+6*k)) c (count d e k).1 (count d e k).2 := by
  obtain ⟨q,g⟩ := ready h
  exact ⟨q,fun k => by rw [Carrier.add];exact visit (states g k)⟩

end Bank
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
