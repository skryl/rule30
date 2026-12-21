import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffBoard

/-!
All cells below the operand are unchanged by layout clipping.
The operand enters by XOR with an assignment-independent polarity.
Thus a literal can drive the write on the same physical orbit.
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

def valid (w : Kit α) := w.terminal.Works w.cutoff
def result (w : Kit α) (r : α → Bool) := w.terminal.atScore w.cutoff (w.score r)
def bit (w : Kit α) (r : α → Bool) :=
  (w.result r).testBit (w.terminal.width-1)

theorem compute (v : w.valid) (r : α → Bool) :
    Window (steps (w.shifted r) w.time) w.base w.terminal.width (w.result r).testBit := by
  rw [shifted,time,←steps_add,Nat.add_sub_of_le
    (show 2≤w.terminal.delay w.fee w.cutoff by unfold Terminal.delay;omega)]
  exact padded (m:=w.pads) (j:=w.header.fee) v (Cascade.Head.room _ _)
    (Cascade.Head.launch r w.header.formula w.header.pins w.stock)
    ((Cascade.Head.shape r w.header.formula w.header.pins).endAt w.stock)

theorem read (v : w.valid) (r : α → Bool) (d : Bool) (l : i<w.terminal.width-1) :
    Rule30.run (w.board r d) w.time (↑w.time-↑(w.base+i:Nat))=(w.result r).testBit i := by
  rw [board,sample]
  refine Eq.trans ?_ (compute v r i (by omega))
  apply local_steps
  intro j p _
  rw [initial,if_pos (by unfold last;omega)]

theorem target (v : w.valid) (r : α → Bool) (d : Bool) :
    Rule30.run (w.board r d) w.time w.site=(w.bit r ^^ w.polarity ^^ d) := by
  have h : steps (w.shifted r) w.time w.last=w.bit r :=
    compute v r _ (by have z := Terminal.Works.wide v;omega)
  have e : ∀i<w.last,w.initial r d i=w.shifted r i := by
    intro i l; rw [initial,if_pos l]
  have p : w.initial r d w.last=d := by rw [initial,if_neg (by omega),if_pos rfl]
  rw [board,site,sample]
  by_cases m : w.polarity=d
  · have z : steps (w.initial r d) w.time w.last=steps (w.shifted r) w.time w.last := by
      apply local_steps
      intro i l _
      by_cases q : i=w.last
      · rw [q,p,w.endRay r,m]
      exact e _ (by omega)
    rw [z,h,m,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have z := first_difference w.time e (by rw [p,w.endRay r]; exact Ne.symm m)
  rw [h] at z
  generalize steps (w.initial r d) w.time w.last = x at *
  revert m z
  cases w.polarity <;> cases d <;> cases w.bit r <;> cases x <;> decide

theorem budget (v : w.valid) :
    w.last+1≤18922+12940*Tally.work w.header.formula+232*w.header.pins.length+48*w.pads+w.terminal.width ∧
    w.time≤13822+9144*Tally.work w.header.formula+156*w.header.pins.length+36*w.pads := by
  obtain ⟨u,q,-⟩ := Tally.estimates w.header.formula
  have z := Terminal.Works.safe v
  have h := Terminal.Works.wide v
  simp only [last,base,margin,time,fee,Terminal.delay,Cascade.Header.boundary,Cascade.Header.fee,
    Cascade.Head.boundary,Cascade.Head.age,Flag.Stem.width,Flag.Stem.fee]
  omega

end Kit

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
