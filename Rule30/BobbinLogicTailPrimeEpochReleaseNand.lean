import Rule30.BobbinLogicTailPrimeEpochReleaseRegister

/-!
The generated bit enters a NAND fold. The programmed inputs are
fixed independently of its value. Every checkpoint is on one orbit,
including the indefinitely repeated readings of the final answer.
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
variable {α : Type}

private theorem agrees (qs : List Commands.Op) (d : Nat) (x y : Row)
    (p : Rule30.Register.Ready x qs 0 d) (q : Rule30.Register.Ready y qs 0 d) :
    Carrier.Agree 8 x y := by
  intro j l
  by_cases h : j≤0
  · exact (p.left _ h).trans (q.left _ h).symm
  obtain ⟨i,s,rfl⟩ : ∃i : Nat,i<8 ∧ j=↑i+1 :=
    ⟨(j-1).toNat,by omega,by omega⟩
  exact (p.data i s).trans (q.data i s).symm

theorem same (r : Formula α) (src : List Bool → List Commands.Op)
    (a : Bool) (v : α → Bool) (w : List Bool) (t : Nat) :
    Carrier.Agree 8
      (Carrier.ray (setup r (src w) a v) (start r+t))
      (Carrier.ray ((Rule30.Register.encoder src).row (a::r.eval v::w)) t) := by
  rw [Carrier.add]
  exact (agrees _ _ _ _ (issue r (src w) a v)
    (Rule30.Register.initial src w a (r.eval v))).after t

theorem fold (r : Formula α) (a : Bool) (v : α → Bool) (u w : List Bool) :
    let x := setup r (Rule30.Nand.source (u++w)) a v
    let t := start r+Rule30.Nand.ticks u
    Rule30.run x t (8-↑t)=Rule30.Nand.value a (r.eval v) u :=
  (same r Rule30.Nand.source a v (u++w) (Rule30.Nand.ticks u) 8 (by decide)).trans
    (Rule30.Nand.read a (r.eval v) u w)

theorem forever (r : Formula α) (a : Bool) (v : α → Bool) (w : List Bool) (k : Nat) :
    let x := setup r (Rule30.Nand.source w) a v
    let t := start r+(Rule30.Nand.ticks w+1+4*k)
    Rule30.run x t (8-↑t)=Rule30.Nand.value a (r.eval v) w :=
  (same r Rule30.Nand.source a v w (Rule30.Nand.ticks w+1+4*k) 8 (by decide)).trans
    (Rule30.Nand.output a (r.eval v) w k)

end West

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
