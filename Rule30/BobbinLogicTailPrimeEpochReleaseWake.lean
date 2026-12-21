import Rule30.BobbinLogicTailPrimeEpochReleasePlace
import Rule30.TransitWakeCounter
import Rule30.TransitWakeReceive

/-!
A generated formula bit enters any chosen address of the protected
left-moving register at a fixed date. All lower bits are an independent
word. Further four-tick transitions use the same map at every width.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace West
open Rule30.Complexity
set_option maxHeartbeats 700000

variable {α : Type}

def memory (i : Nat) (w : Arithmetic.Tape) : Row := fun j =>
  if j=Transit.Wake.site i then false else Transit.Wake.target 1 i w j

def install (r : Formula α) (i : Nat) (w : Arithmetic.Tape) (v : α → Bool) :=
  place r (Transit.Wake.site i) (memory i w) v

private theorem positive (i : Nat) : 0<Transit.Wake.site i := by
  have h := (Transit.Wake.seed.mark.ready i).1
  unfold Transit.Wake.site;omega

private theorem prepared (i : Nat) (w : Arithmetic.Tape) :
    Carrier.Agree 0 (memory i w) Carrier.background := by
  have h := (Transit.Wake.seed.mark.after (8+4*Transit.Wake.choose Transit.Wake.seed 8 i w)).left
  rw [Nat.zero_add,Transit.Wake.cycle,show 8=0+4*2 by rfl,Transit.Wake.cycle,Transit.Wake.start] at h
  intro j l
  rw [memory,if_neg (by have := positive i;omega)]
  exact h j l

theorem template (r : Formula α) (i : Nat) (w : Arithmetic.Tape) :
    let hi := Transit.Wake.site i-8-delta r
    (∀v j,j≤-↑(28*start r:Nat) → install r i w v j=Carrier.background j) ∧
    (∀v j,hi<j → install r i w v j=false) ∧
    ∀j, ∃p : Positive.Pin α,∀v,install r i w v j=Positive.load v p := by
  refine ⟨?_,fun v j => far _ _ _ _ _,fun j => wires _ _ _ _⟩
  intro v j l
  obtain ⟨n,rfl⟩ : ∃n : Nat,j= -↑n := ⟨(-j).toNat,by omega⟩
  have h := anchored r v (positive i) (prepared i w) n (by omega)
  rw [Commands.edge,Carrier.ray,Int.ofNat_zero,Int.sub_zero,Rule30.run] at h
  exact h

theorem landed (r : Formula α) (i : Nat) (w : Arithmetic.Tape) (v : α → Bool) :
    Transit.Wake.Written (Carrier.ray (install r i w v) (start r)) 1 i w (r.eval v) := by
  obtain ⟨g,b⟩ := side r (Transit.Wake.site i) (memory i w) v
  constructor
  · intro j l
    rw [install,g j l,memory,if_neg (by omega)]
  rw [install,b,memory,if_pos rfl,Bool.false_xor]

theorem values (r : Formula α) (i : Nat) (w : Arithmetic.Tape) (v : α → Bool) (q k : Nat)
    (l : k≤i) :
    let t := start r+4*q
    Rule30.run (install r i w v) t (Transit.Wake.site k-↑t)=
      Arithmetic.iterate (Transit.Wake.update4 1) q (Transit.Wake.loadedWord w i (r.eval v)) k := by
  have h := (landed r i w v).compute q k (by omega)
  rw [Transit.Wake.data,←Carrier.add] at h
  exact h

theorem use (r : Formula α) (i : Nat) (w : Arithmetic.Tape) (v : α → Bool)
    (j : Nat) (l : Transit.Wake.clock i<j) :
    let x := install r i w v
    let t := start r+j
    let b := Carrier.ray x t (Transit.Wake.site i)
    Carrier.ray x (t+1) (Transit.Wake.site i+2)=(!b) ∧
    Carrier.ray x (t+2) (Transit.Wake.site i+3)=(b && !Carrier.ray x (t+1) (Transit.Wake.site i+3)) := by
  have h := (landed r i w v).control j l
  rw [←Carrier.add,←Carrier.add,←Carrier.add,←Nat.add_assoc,←Nat.add_assoc] at h
  exact h

end West

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
