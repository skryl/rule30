import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagActive
import Rule30.ComplexityShieldFrame
import Rule30.ComplexityHistory
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPower

/-!
One shield after the three tests suffices at every initial count age.
The fixed part of the preloaded sensor has width linear in that age.
An arbitrary continuation is recovered after exactly 120 (84+j) ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Flag
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Shield (Frame)

variable {x s : Tape} {n i j k : Nat} {a : Fin 5} {f : Tape → Tape}

theorem tiles (w : List Tile) : Prefix (tape w) (span w) :=
  ⟨Prime.tail w,Prime.early w⟩

theorem timed : Frame phase 456 316 :=
  ((Frame.plain (tiles Weight.clear)).delay 11).thenDo
    (((Frame.plain (Trio.Logic.fixed Weight.Six.raw.testBit 114)).inverse
      Weight.Six.prelude.reverse).thenDo
      ((Frame.plain (tiles Weight.Six.suffix)).delay 9))

theorem aligned : Frame sensor 1458 (12*84) :=
  timed.thenDo (timed.thenDo (timed.thenDo
    ((Frame.plain (tiles Weight.Six.back)).delay 5)))

def length (j : Nat) := 1458+168*(84+j)
def stock (j : Nat) (s : Tape) := reserve j (sensor (Shield.barrier (84+j) s))

theorem separate (j : Nat) :
    ∃p : Tape → Tape, Prefix p (length j) ∧
      ∀s, stock j s=p (reserve (10*(84+j)) s) :=
  aligned.install j

theorem factor (j : Nat) (h : Prefix f n) :
    ∃p : Tape → Tape, Prefix p (n+length j) ∧
      ∀s, f (stock j s)=p (reserve (10*(84+j)) s) := by
  obtain ⟨p,b,e⟩ := separate j
  exact ⟨_,h.thenDo b,fun s => congrArg f (e s)⟩

theorem deliver (hn : 2≤n) (h : Weight.State x n (j+5*i) a) (d : drop x n=stock j s) :
    let b := decide (i=0)
    Running (steps x (120*(84+j))) (n+length j) (residue b) b ∧
      drop (steps x (120*(84+j))) (n+length j)=s := by
  have e : drop (steps x (12*j)) n=sensor (Shield.barrier (84+j) s) := by
    rw [Repeat.before,show trace _ _ _=stack j from h.pulses.split.1,d,stock,reserve,Repeat.packed]
  obtain ⟨p,q⟩ := test hn h.delay e
  have r := Shield.repair (84+j) (by omega) p q
  rw [←steps_add,←steps_add,show 12*j+(1008+108*(84+j))=120*(84+j) by omega,
    Nat.add_assoc n] at r
  exact r

/-- If every continuation has been restored at the same time, the
shield sent the entire prescribed history, including its first two ticks. -/
theorem elapsed (p : ∃g : Tape → Tape, Prefix g n ∧ ∀s, f s=g (reserve k s))
    (h : ∀s, drop (steps (f s) (12*k)) n=s) (s : Tape) :
    Distance (f s) n k := by
  obtain ⟨g,b,e⟩ := p
  apply History.faithful
  intro z
  let r := fillTrace (stack k) z
  have t : ∀i<n, f s i=f r i := by
    intro i l
    rw [e s,e r]
    exact b.same _ _ i l
  have u := Machine.Fixed.tickSame t (12*k)
  have w := (Profile.launch u (12*k)).trans
    (Profile.launch (x:=steps (f r) (12*k)) (y:=steps (f r) (12*k)) (n:=n)
      (fun _ _ => rfl) (12*k)).symm
  have q := h r
  rw [Repeat.before,←w,e r,b.endAt,reserve,show r=fillTrace (stack k) z by rfl,Repeat.unpacked] at q
  exact q

theorem historyAt (hn : 2≤n) (w : Prefix f n)
    (h : ∀s, Weight.State (f s) n (j+5*i) a) (s : Tape) :
    Distance (f (stock j s)) (n+length j) (10*(84+j)) := by
  refine elapsed (f:=fun t => f (stock j t)) (factor j w) ?_ s
  intro t
  rw [show 12*(10*(84+j))=120*(84+j) by omega]
  exact (deliver hn (h _) (w.endAt (stock j t))).2

end Field.Pair.Prime.SixPulse.Command.Flag
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
