import Rule30.QueueDialTallResult

/-!
A shared four-cell reset at the west of a phase-coded strip.
The phase comes solely from the initial word. The alarm gate
checks fixed patterns, without knowing which word was installed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
open Vote (Bits)
open Plan.Packed (ones)
open Watched.Control.Motion.Vault (Ray.walk)

def shift := 41943040
def initial := 0x6be71ec8a77517641e
def phase (v : Bits) := shift+Common.start v
def raw (v : Bits) := (Ray.walk initial (Common.start v) <<< 4) ||| 8
def date (v : Bits) := 112*Tri.duration v
def when (v w : Bits) := Common.launch w-Common.start v
def window := 2*Common.cycle

def upperKey (v : Bits) : Nat :=
  if v.a then
    if v.b then (if v.c then 0x796 else 0x1995)
    else (if v.c then 0x124a else 0x1966)
  else
    if v.b then (if v.c then 0x1851 else 0x1806)
    else (if v.c then 0xae3 else 0xcee)

def accepts (v : Bits) (q : Nat) :=
  if v.a then
    if v.b then (if v.c then q==8 || q==10 else q==4 || q==7)
    else (if v.c then q==13 || q==15 else q==8 || q==11)
  else
    if v.b then (if v.c then q==8 || q==10 else q==5 || q==7)
    else (if v.c then q==5 || q==7 else q==0 || q==2)

def pack (f : Nat → Bool) :=
  (f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+8*(f 3).toNat

/-- Avoid masking each individual prefix-XOR step. The same
independent verification still checks all cyclic equations. -/
def compact (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 =>
    let y := compact x i
    y ^^^ (y <<< (2^i))

def step (s : Roll.Pair) (b : Bool) : Roll.Pair :=
  let p := s.P
  let u := s.x ||| s.y
  let z := (compact ((u <<< 1) ||| b.toNat) s.n) &&& ones p
  let flip := ((z ^^^ u).testBit (p-1) ^^ b)
  ⟨s.n+flip.toNat, if flip then z ||| ((z ^^^ ones p) <<< p) else z,Roll.copy p s.x flip⟩

def build (z : Nat) : Nat → Roll.Pair
  | 0 => ⟨0,0,0⟩
  | i+1 => step (build z i) (z.testBit (74-i))

def check (z : Nat) : Nat → Bool
  | 0 => true
  | i+1 => Roll.verified (build z i) (build z (i+1)) (z.testBit (74-i)) && check z i

def sample (z t : Nat) := pack fun i =>
  let s := build z (75-i)
  s.x.testBit (t%s.P)

def good (z : Nat) (v : Bits) :=
  check z 75 &&
  (List.range 4).all (fun i => window%(build z (75-i)).P==0) &&
  Vote.cube.all fun w =>
    let r := when v w
    (accepts w (sample z r)==(r==date v)) &&
      (accepts w (sample z (r+Common.cycle))==(r==date v))

private theorem compactBit (p x d i : Nat) :
    ((compact x d) &&& ones p).testBit i=(Alarm.integrate (ones p) x d).testBit i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [compact,Alarm.integrate,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,
      Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,←ih i,←ih (i-2^d),
      Nat.testBit_and,Nat.testBit_and,Plan.Packed.ones_bit,Plan.Packed.ones_bit]
    by_cases l : i<p
    · simp only [decide_eq_true l,decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le i (2^d)) l),Bool.and_true]
    simp [l]

private theorem stepEq (s : Roll.Pair) (b : Bool) : step s b=Roll.step s b := by
  have q (p x d : Nat) : (compact x d &&& ones p)=Alarm.integrate (ones p) x d :=
    Nat.eq_of_testBit_eq (compactBit p x d)
  simp only [step,Roll.step,q]

theorem buildEq (z i : Nat) : build z i=Roll.build z 75 i := by
  induction i with
  | zero => rfl
  | succ i h => rw [build,Roll.build,h,stepEq]

theorem checkEq (z i : Nat) : check z i=Roll.check z 75 i := by
  induction i with
  | zero => rfl
  | succ i h => rw [check,Roll.check,h,buildEq,buildEq]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Solo
