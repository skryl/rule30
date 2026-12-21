import Rule30.BobbinRelayRailTwinQuartetPort

/-!
Two bits of the initial 512-ray field suffice for a controlled
transposition. Both copies have positive polarity. The remaining
1524 rays return the four states to the original marker interface.
The final four ordinary gates close the clock phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000

def headBits : Bool → Nat
  | false => 0xc2a2e3c185261dfc2a2e3c185261dfc2a2e3c185261d08904988135fd319df8ff5c3e527ab6cf24d845c7830a92e3fe53b4b00ef13d5c3e527abb3c80f5d4de0
  | true => 0xc2a2e3c185261dfc2a2e3c185261dfc2a2e3c185261d08904988135fd319df8ff5c3e501eb6cf24d845c7830a92e3fe53b4b00ef13d5c3e527abb3c80f5d4de0

def front (b : Bool) : Card where
  bits := headBits b
  span := 512
  time := 390
  clock := pulse
  stable := by cases b <;> constructor <;> first | (apply steady <;> decide +kernel) | decide +kernel

def back : Card where
  bits := 0xbfa6204d6d2c469bfa6204d6d2c469bfa6204d6d2c469bfa58a34d7f4b11a6da3dd9e527abb3c80f5c3e527abb3c80f5c3e527abb3c80f5c3e501eadc416014971d830a2f2234db47bb3c80f5c3e527abb3c80f5c3e527abb3c80f5c3e527abb3c80f5b67901ea0622f8549877f0a8b8f06149877f0a8b8f06149877f0a8b8f06149877f0a8b8f0614971a81bfa628d37f4b2c3203d5c3e527ab6cf203d70f949eaecf203d70f949eaecf203d70f9407adb3c9361171dfc2a2e3c185261df
  span := 1524
  time := 1133
  clock := digits "121021202021212"
  stable := by constructor <;> first | (apply steady <;> decide +kernel) | decide +kernel

def exchange : Bool → Label → Label
  | true,.a => .b
  | true,.b => .a
  | _,j => j

def delay : Label → Nat
  | .a | .d => 1
  | .b | .c => 4

def middle : Label → Marks
  | .a => [digits "0200002122121", digits "0200002122202"]
  | .b => [digits "0202020202020202000", digits "0202020202020202001",
      digits "020202020202020201", digits "020202020202020202", digits "02020202020202021"]
  | .c => [digits "0212122201", digits "02121222020"]
  | .d => [digits "020002020122", digits "02000202020"]

def next : Label → Label
  | .a => .b
  | .b => .c
  | .c => .d
  | .d => .a

theorem frontClock (b : Bool) :
    Rule30.LampStop.Quint.Digit.Rotation (front b).clock (front b).time
      (past (front b).clock (front b).time) := by
  change Rule30.LampStop.Quint.Digit.Rotation pulse 390 (past pulse 390)
  constructor <;> decide +kernel

theorem backClock :
    Rule30.LampStop.Quint.Digit.Rotation back.clock back.time (past back.clock back.time) := by
  constructor <;> decide +kernel

def base : Nat := 0xc185261dfc2a2e3c185261dfc2a2e3c185261dfc2a2e3fe53b4b11a6b69601de27abb3c80f56e20b00a4c3b061525c6a06fe96586407abb3c80f5c3e5eedf70e
def patch (b : Bool) := base ||| (b.toNat <<< 222) ||| (b.toNat <<< 225)

theorem wires (b : Bool) (i : Nat) :
    (patch b).testBit i=if i=222 ∨ i=225 then b else base.testBit i := by
  by_cases p : i=222
  · subst i
    cases b <;> decide +kernel
  by_cases q : i=225
  · subst i
    cases b <;> decide +kernel
  rw [if_neg (by omega)]
  have no (k : Nat) (h : i≠k) : (b.toNat <<< k).testBit i=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases z : k≤i
    · simp [z,Nat.testBit_lt_two_pow (x:=b.toNat)
        (Nat.lt_of_lt_of_le (show b.toNat<2^1 by cases b <;> decide)
          (Nat.pow_le_pow_right (by decide) (show 1≤i-k by omega)))]
    simp [z]
  rw [patch,Nat.testBit_or,Nat.testBit_or,no 222 p,no 225 q,Bool.or_false,Bool.or_false]

theorem stored (b : Bool) (i : Nat) (h : i<512) :
    (front b).raw 6 i=(patch b).testBit i := by
  have e : Repeat.manyBits (pulse.take 6) (patch b)%2^512=(headBits b)%2^512 := by
    cases b <;> decide +kernel
  have t : ∀j<512,(headBits b).testBit j=fillTrace (pulse.take 6) (patch b).testBit j := by
    intro j hj
    have r := congrArg (fun m : Nat => m.testBit j) e.symm
    simp only [Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and] at r
    rw [Repeat.many_ok]
    exact r
  have y := Stage.Zero.Cycle.undo t (pulse.take 6) i h
  rw [Repeat.unpacked] at y
  exact y

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
