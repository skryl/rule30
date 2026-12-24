import Rule30.BobbinLogicTailPrimeEpochSwitchReceive

/-!
Keep the east origin fixed instead of translating the patch for
the zero certificate. For each initial controller, all operands
then use identical physical read rays and observation dates. In
particular increasing the high operand changes nothing in the
initial patch strictly below its first physical digit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
open Readout

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

variable {s : Tape} {R : Nat → Nat} {d i m x y : Nat}
variable {p : Chain.Signs} {u : Nat → Bool}

/-- All data-dependent decisions and every choice of input use this
    same time formula. -/
def moment (i wait t : Nat) := time (stage (2^i*(4*t+wait)+Chain.delay i))

def trace (w : Tape) (R : Nat → Nat) (i wait : Nat) : Split.Signals :=
  fun t j =>
    let q := moment i wait t
    Rule30.run (row false w) q (↑q-↑(37+R (i+(j+2)):Nat))

theorem direct (w : Tape) (R : Nat → Nat) (i wait : Nat) :
    trace w R i wait=Split.rows w R i wait := by
  funext t j
  exact (raw false w (moment i wait t) (R (i+(j+2)))).symm

/-- Adding one to the high input leaves the strict lower prefix
    intact. The whole lower history is therefore unchanged. -/
theorem next (h : Tower s d R) (i : Nat) (p : Chain.Signs) (c : Pair)
    (hx : x<2^m) (hy : 0<y) :
    Same (R (i+(m+2))) (Split.compile s R i p c m x (y+1))
      (Split.compile s R i p c m x y) := by
  let f := physical s R i p
  let ref := reference s R i p
  let n := Split.setting f m x y-1
  let k := position ref R i c+4*n
  have v := (Split.independent f hx hy).1
  have z : Split.setting f m x (y+1)-1=n+2^m := by
    rw [Split.setting_add f m x hy,Nat.mul_one]
    unfold n
    omega
  have q : position ref R i c+4*(n+2^m)=k+4*2^m := by unfold k;omega
  have deg : 16*(2^i*(k+4*2^m))=16*(2^i*k)+2^(4+(i+(m+2))) := by
    rw [Nat.mul_add (2^i),Nat.mul_add 16,Nat.pow_add,Nat.pow_add 2 i,
      Nat.pow_add 2 m,Nat.mul_comm (2^m) 4]
  have tower' : Tower ref (edgeBound d i (Readout.base s R i p)) R := h.shift i _
  dsimp only [Split.compile,install,loadTime,shift,program]
  rw [z,q,deg]
  exact ((tower'.level _).during _).1

theorem lower (h : Tower s d R) (i : Nat) (p : Chain.Signs) (c : Pair)
    (hx : x<2^m) (hy : 0<y) :
    Same (R (i+(m+2))) (Split.compile s R i p c m x y)
      (Split.compile s R i p c m x 1) := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases z : y=0
    · subst y;exact fun _ _ => rfl
    exact (next h i p c hx (by omega : 0<y)).trans (ih (by omega))

theorem physical_trace (h : Tower s d R) (a : Device s R i u p)
    (c : Pair) (hx : x<2^m) (hy : 0<y) :
    let f := physical s R i p
    let w := Split.compile s R i p c m x y
    trace w R i (delayToCarry s R i p c)=(fun t => f (Split.setting f m x y+t)) := by
  dsimp only
  rw [direct]
  exact funext (Split.rows_eq h a c hx hy)

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
