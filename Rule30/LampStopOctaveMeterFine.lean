import Rule30.LampStopOctaveMeterReceiver

/-!
A dense late-arrival test. For each possible reader phase we check all
17-cell windows lying strictly west of its eventual mark, down to eight
cells past the western limit of the final diagonal. Packed bit masks test
all possible starting positions at once.
-/
namespace Rule30.LampStop.Octave.Meter.Fine
open HiddenFollow.Phase
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark pattern)
open Plan.Packed (ones ones_bit)
open Packet (Has evolve)

def matchesAt : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,m => m
  | n+1,x,y,m =>
    let z := m &&& x
    matchesAt n (x >>> 1) (y >>> 1) (if y.testBit 0 then z else m ^^^ z)

theorem matches_bit {x y m n k : Nat} (h : m.testBit k=true)
    (q : ∀i,i<n → x.testBit (k+i)=y.testBit i) : (matchesAt n x y m).testBit k=true := by
  induction n generalizing x y m with
  | zero => exact h
  | succ n ih =>
    rw [matchesAt]
    apply ih
    · have f := q 0 (by omega)
      rw [Nat.add_zero] at f
      cases e : y.testBit 0 <;> simp [Nat.testBit_and,Nat.testBit_xor,h,f,e]
    intro i l
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,
      show 1+(k+i)=k+(1+i) by omega,q _ (by omega)]

def guard (r x : Nat) :=
  let test (d : Bool) := matchesAt 17 (x >>> 511) (pattern d) (ones (r+8)) == 0
  test false && test true

def sweep : Nat → Nat → Bool
  | 0,_ => true
  | r+1,a => guard (r+1) a && sweep r (Plan.Packed.update 1 a)

theorem step {r a t : Nat} (h : sweep r a=true) (l : t<r) :
    guard (r-t) (evolve a t)=true := by
  induction r generalizing a t with
  | zero => omega
  | succ r ih =>
    rw [sweep,Bool.and_eq_true] at h
    cases t with
    | zero => exact h.1
    | succ t => rw [evolve,Nat.succ_sub_succ_eq_sub];exact ih h.2 (by omega)

theorem excluded {r a j : Nat} {x : Row} (h : guard r a=true)
    (m : Has x 0 (536+r) a) (l : 511≤j) (u : j<519+r) (d : Bool) : ¬Mark x j d := by
  intro g
  have b : matchesAt 17 (a >>> 511) (pattern d) (ones (r+8))=0 := by
    simp only [guard,Bool.and_eq_true,beq_iff_eq] at h
    cases d
    · exact h.1
    exact h.2
  have y : (matchesAt 17 (a >>> 511) (pattern d) (ones (r+8))).testBit (j-511)=true := by
    apply matches_bit
    · rw [ones_bit,decide_eq_true (by omega)]
    intro i w
    rw [Nat.testBit_shiftRight,show 511+(j-511+i)=j+i by omega,m _ (by omega),
      Int.zero_add,Int.natCast_add,g i w]
  simp [b] at y

set_option maxRecDepth 16000
set_option maxHeartbeats 140000000
set_option Elab.async false
theorem checked (s : State) : sweep (Tally.mark s) (HiddenFollow.Phase.seed s true)=true := by
  cases s <;> decide +kernel

end Rule30.LampStop.Octave.Meter.Fine
