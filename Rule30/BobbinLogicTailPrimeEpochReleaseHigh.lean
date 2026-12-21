import Rule30.BobbinLogicTailPrimeEpochReleasePorts

/-!
A score difference of 2^k reaches a concrete cell and selects an
operation on the two following initial bits. The orientation and
the single extra tick, if needed, are fixed across both scores and
all settings of those two bits. No edits occur along the orbit.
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

variable {α : Type} {s : Tape} {d k n : Nat}

theorem rawRead (x : Tape) (m t n : Nat) (e : Bool) :
    data (RingScan.row x) m (t+e.toNat) (n+2)=
      read n e (data (RingScan.row x) m t) := by
  cases e
  · rfl
  dsimp only [read,data]
  simp only [SixPulse.sample,Nat.add_assoc]
  rw [←Nat.add_assoc m n 2,←Nat.add_assoc m n 1]
  rfl

theorem Hit.route (h : Hit s k n) (u : Tally.Program α) (r : Formula α)
    (m : Nat) (b : Bool) :
    ∃e a p c : Bool,∀ (v : α → Bool) (w d y : Bool) (z : Tape),
      Tally.total v u=branch m k w → r.eval v=b →
      let x := board v u r (attach s n d y z)
      let t := tick (index v u r)
      let j := boundary u r
      data x j (t+e.toNat) (n+2)=(y ^^ signed a p c w d) := by
  obtain ⟨e,a,p,c,f⟩ := h.control [] (offset (Initial.program u r)+m) b
  refine ⟨e,a,p,c,?_⟩
  intro v w d y z g l
  have q : index v u r=branch (offset (Initial.program u r)+m) k w := by
    rw [index,g,branch,branch,Nat.add_assoc]
  dsimp only
  rw [board,rawRead,←board,output,q,l]
  exact f w d y z

def scale (p : Formula α) (k : Nat) : Tally.Program α := [(p,2^k)]

theorem binary (v : α → Bool) (p : Formula α) (k : Nat) :
    Tally.total v (scale p k)=branch 0 k (p.eval v) := by
  simp only [scale,Tally.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Tally.score,Nat.add_zero,branch,Nat.zero_add]

theorem high (h : Hit s k n) (p : Formula α) :
    ∃e a b c : Bool,∀ (v : α → Bool) (d y : Bool) (z : Tape),
      let u := scale p k
      let x := board v u .zero (attach s n d y z)
      let t := tick (index v u .zero)
      let j := boundary u .zero
      data x j (t+e.toNat) (n+2)=(y ^^ signed a b c (p.eval v) d) := by
  obtain ⟨e,a,b,c,f⟩ := h.route (scale p k) .zero 0 false
  exact ⟨e,a,b,c,fun v d y z => f v (p.eval v) d y z (binary v p _) rfl⟩


theorem cost (v : α → Bool) (p : Formula α) (k : Nat) :
    let u := scale p k
    let w := 29*(1+4^Rule30.Two.Barrington.rank p)+1+4*2^k
    boundary u .zero+8≤2823+12940*w ∧ tick (index v u .zero)+1≤2040+9156*w := by
  have h : Tally.work (Initial.program (scale p k) .zero)=29*(1+4^Rule30.Two.Barrington.rank p)+1+4*2^k := by
    simp only [Tally.work,Tally.gates,Tally.capacity,Initial.program,Initial.quadruple,scale,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      show Rule30.Two.Barrington.rank (Formula.zero : Formula α)=0 by rfl,Nat.pow_zero,Nat.add_assoc]
  have e := budget v (scale p k) .zero
  dsimp only at e
  rw [h] at e
  exact e

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
