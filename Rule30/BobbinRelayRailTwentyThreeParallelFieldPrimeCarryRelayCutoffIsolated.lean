import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffThreshold

/-!
A single decision cell next to a forced zero directly toggles
a live physical target. The last theorem isolates the effect of a
one-cell change, separately from ordinary execution.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Rule30.Complexity
open Positive (Pin)
open Cascade (Header)
variable {α : Type}

namespace Kit

variable {w : Kit α}


/-- A single decision cell carries the threshold up to polarity and
its neighbor to the east is zero. A writable target immediately
west of this pair is toggled on this very condition. -/
theorem isolatedWrite (w : Kit α) (r : α → Bool) (d : Bool)
    (a : w.terminal=isolated) (l : w.cutoff≤16) :
    let v := Rule30.run (w.board r d)
    let t := w.time
    let z := w.site
    v t z=(w.high r ^^ w.polarity ^^ d) ∧ v t (z+1)=false ∧
    v (t+1) z=(v t (z-1) ^^ v t z) := by
  obtain ⟨q,f⟩ := Terminal.passes isolated_ok l
  have v : w.valid := by rw [valid,a];exact q
  have z := f (w.score r)
  rw [control,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at z
  have h : w.bit r=w.high r := by rw [bit,result,a];exact z.2
  have g := lower (i:=25) (j:=1) v r d (by rw [a];rfl) (by omega)
  rw [show ((1:Nat):Int)=1 by rfl,result,a,z.1] at g
  refine ⟨by rw [target v,h],g,?_⟩
  dsimp only
  rw [Rule30.run,Rule30.step,Rule30.localRule,g,Bool.or_false]

/-- Separate diagnostic. Changing the generated decision alone
always reverses the following write. -/
theorem force (w : Kit α) (r : α → Bool) (a : w.terminal=isolated) (l : w.cutoff≤16) :
    let v := Rule30.run (w.board r w.polarity)
    let t := w.time
    let z := w.site
    v t z=w.high r ∧ v (t+1) z=(v t (z-1) ^^ w.high r) ∧
    changed v t z (!v t z) (t+1) z=(!v (t+1) z) := by
  have q := isolatedWrite w r w.polarity a l
  dsimp only at q ⊢
  have h := q.1
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at h
  refine ⟨h,by rw [q.2.2,h],?_⟩
  rw [changed,if_neg (by omega),show w.time+1-w.time=1 by omega,Rule30.run,Rule30.run,
    Rule30.step,Rule30.localRule,setBit,if_neg (by omega),setBit,if_pos rfl,setBit,
    if_neg (by omega),q.2.1,q.2.2,Bool.or_false]
  simp

end Kit

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
