import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffNormal

/-!
Raw threshold in one cell for cutoffs through 32. The shorter
coupled field sends a live threshold through the very next Rule 30
update with a fresh operand for cutoffs through 20.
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


theorem lower (v : w.valid) (r : α → Bool) (d : Bool)
    (e : i+j=w.terminal.width-1) (a : 0<j) :
    Rule30.run (w.board r d) w.time (w.site+↑j)=(w.result r).testBit i := by
  rw [site,show (↑w.time:Int)-↑w.last+↑j=↑w.time-↑(w.base+i:Nat) by unfold last;omega]
  exact read v r d (by omega)

theorem reference (v : w.valid) (r : α → Bool) :
    Rule30.run (w.board r w.polarity) w.time w.site=w.bit r := by
  rw [target v,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

/-- One raw threshold bit. The upper bound is on the requested
cutoff. It places no restriction on the score itself. -/
theorem threshold (w : Kit α) (r : α → Bool) (a : w.terminal=wide) (l : w.cutoff≤32) :
    Rule30.run (w.board r w.polarity) w.time w.site=w.high r := by
  obtain ⟨q,f⟩ := Terminal.passes wide_ok l
  have v : w.valid := by rw [valid,a];exact q
  rw [reference v,bit,result,a]
  exact beq_iff_eq.mp (f (w.score r))

/-- A pair of simultaneous cells gives the threshold via NOR.
The target at this date is an independent literal up to polarity.
One actual Rule 30 update combines the two quantities. -/
theorem coupledWrite (w : Kit α) (r : α → Bool) (d : Bool)
    (a : w.terminal=coupled) (l : w.cutoff≤20) :
    let v := Rule30.run (w.board r d)
    let t := w.time
    let z := w.site
    v t z=(!(w.polarity ^^ d)) ∧
    (v t (z+1) || v t (z+2))=(!w.high r) ∧
    v (t+1) (z+1)=(w.high r ^^ w.polarity ^^ d) := by
  obtain ⟨q,f⟩ := Terminal.passes coupled_ok l
  have v : w.valid := by rw [valid,a];exact q
  have z := f (w.score r)
  rw [pair,Bool.and_eq_true,beq_iff_eq] at z
  have c : Rule30.run (w.board r d) w.time w.site=(!(w.polarity ^^ d)) := by
    rw [target v,bit,result,a]
    change ((coupled.atScore w.cutoff (w.score r)).testBit 23 ^^ w.polarity ^^ d) = _
    rw [z.1,Bool.xor_assoc];simp
  have g : (Rule30.run (w.board r d) w.time (w.site+1) ||
      Rule30.run (w.board r d) w.time (w.site+2))=(!w.high r) := by
    have g1 := lower (i:=22) (j:=1) v r d (by rw [a];rfl) (by omega)
    have g2 := lower (i:=21) (j:=2) v r d (by rw [a];rfl) (by omega)
    rw [show ((1:Nat):Int)=1 by rfl] at g1
    rw [show ((2:Nat):Int)=2 by rfl] at g2
    rw [Bool.or_comm,g1,g2,result,a]
    exact z.2
  refine ⟨c,g,?_⟩
  dsimp only
  rw [Rule30.run,Rule30.step,Rule30.localRule,Int.add_sub_cancel,
    show w.site+1+1=w.site+2 by omega,c,g]
  cases w.high r <;> cases w.polarity <;> cases d <;> rfl

end Kit

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
