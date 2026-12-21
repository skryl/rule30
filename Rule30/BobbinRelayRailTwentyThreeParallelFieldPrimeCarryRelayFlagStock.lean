import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagReserve
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorLayout

/-!
Attach the synchronized count test to any positive-age counter source.
On the actual initial row the entire test region is constant. The
subsequent NOR data keep the usual one-cell placement.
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

variable {x s : Tape} {n i j k : Nat} {a : Fin 5} {f : Tape → Tape}

def program (d : Tape) := tape adapter (Nor.stream d 0)
def build (f : Tape → Tape) (j : Nat) (d : Tape) := f (stock j (program d))

theorem start (hn : 2≤n) (w : Prefix f n)
    (h : ∀s, Weight.State (f s) n (j+5*i) a) (d : Tape) :
    Nor.Ready (steps (build f j d) (120*(84+j)+720)) (n+length j+994) (decide (i=0)) d 0 := by
  obtain ⟨r,e⟩ := deliver hn (h _) (w.endAt (stock j (program d)))
  rw [build,steps_add]
  exact sync (by omega) r e

theorem warm (h : Distance x n k) (e : 1≤k) :
    drop (steps x 2) n=fillTrace Switch.two (drop x n) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  have d := h.split.1.future
  rw [show (stack 1).reverse=Switch.two.reverse++((stack 1).reverse.drop 2) by rfl] at d
  rw [Repeat.before,show trace (steps x 2) n 2=Switch.two from (Live.split d).1]

theorem invariant (d : Tape) (k : Nat) : reserve k (program d)=program d := by
  have h : fillTrace (stack k) (program d)=program d := by
    rw [program,Weight.waiting,Nor.unchanged]
  exact (congrArg (reserve k) h.symm).trans (Repeat.unpacked _ _)

theorem downstream (hn : 2≤n) (w : Prefix f n)
    (h : ∀s, Weight.State (f s) n (j+5*i) a) (d : Tape) :
    drop (steps (build f j d) 2) (n+length j)=
      Switch.load adapter (Nor.Initial.rotated d 0) := by
  have p := historyAt hn w h (program d)
  obtain ⟨g,r,l⟩ := factor j w
  rw [build,warm p (by omega),l,r.endAt,invariant,program,Switch.shifted]
  rfl

theorem continuation (hn : 2≤n) (w : Prefix f n)
    (h : ∀s, Weight.State (f s) n (j+5*i) a) (d : Tape) :
    drop (steps (build f j d) 2) (n+length j+994)=Nor.Initial.rotated d 0 := by
  rw [Rec.split,downstream hn w h,←adapterSize,Switch.load_tail]

def constants (j k : Nat) :=
  if k<length j then fillTrace Switch.two (stock j Switch.zero) k
  else Switch.load adapter Switch.zero (k-length j)

theorem fixedCell (hn : 2≤n) (hj : 1≤j) (w : Prefix f n)
    (h : ∀s, Weight.State (f s) n (j+5*i) a) (d : Tape) (l : k<length j+994) :
    steps (build f j d) 2 (n+k)=constants j k := by
  unfold constants
  split
  next e =>
    have r : ∀t<n+length j,build f j d t=f (stock j Switch.zero) t := by
      obtain ⟨g,p,c⟩ := factor j w
      intro t u
      rw [build,c,c]
      exact p.same _ _ t u
    rw [Machine.Fixed.tickSame r _ _ (by omega)]
    change drop (steps (f (stock j Switch.zero)) 2) n k=_
    rw [warm (h _).pulses (by omega),w.endAt]
  next e =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [←Nat.add_assoc,Nat.add_sub_cancel_left]
    exact (congrFun (downstream hn w h d) r).trans
      (Switch.load_early _ _ _ r (by rw [adapterSize];omega))

end Field.Pair.Prime.SixPulse.Command.Flag
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
