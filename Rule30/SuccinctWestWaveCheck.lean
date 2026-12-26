import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLanes

/-! A finite graph for exact westward motion by one site every eight
ticks. Each of the 65536 lanes starts with a different sixteen-site
window. A predecessor prepends the unique bit forced by Rule 30.
After 33 predecessors every lane repeats after 65 or 67 more. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 16000000

def cone (z : Nat) : Nat → Nat
  | 0 => join side 1 0 z
  | t+1 => update side (cone z t)

def back (z : Nat) :=
  join side 16 (join side 1 (cone z 8 ^^^ (z >>> (side*8))) z) 0

def states : Nat → Nat
  | 0 => bank (fun i => striped i 16) 16
  | k+1 => back (states k)

def diff (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ((a ^^^ b) >>> (side*n)) ||| diff a b n

theorem certificate :
    (diff (states 33) (states 98) 16 &&&
      diff (states 33) (states 100) 16 &&& ones side)=0 := by
  decide +kernel

def Equal (a b j : Nat) := ∀i<16,bit side a i j=bit side b i j

theorem same {a b j n : Nat} (e : (diff a b n).testBit j=false) :
    ∀i<n,bit side a i j=bit side b i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i h
    rw [diff,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_xor] at e
    have d : (a.testBit (side*n+j)=b.testBit (side*n+j)) ∧
        (diff a b n).testBit j=false := by
      revert e
      generalize a.testBit (side*n+j) = x
      generalize b.testBit (side*n+j) = y
      generalize (diff a b n).testBit j = z
      decide +revert
    by_cases l : i<n
    · exact ih d.2 _ l
    rw [show i=n by omega]
    exact d.1

theorem classify (j : Nat) (l : j<side) :
    Equal (states 33) (states 98) j ∨ Equal (states 33) (states 100) j := by
  have e := congrArg (fun w => Nat.testBit w j) certificate
  simp only [Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true,Nat.zero_testBit] at e
  by_cases h : (diff (states 33) (states 98) 16).testBit j=false
  · exact .inl (same h)
  have t : (diff (states 33) (states 98) 16).testBit j=true := by simpa using h
  exact .inr (same (by simpa [t] using e))

end Rule30.Succinct.West.Wave
