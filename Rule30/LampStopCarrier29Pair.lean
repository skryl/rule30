import Rule30.LampStopCarrier29Arrival

/-! Two markers on the same period-29 carrier. The next plate charges one extra period only on a high marker. -/
namespace Rule30.LampStop.Carrier29.Pair
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048


/-- A loaded parity marker, a conditional charge and a clean release. -/
inductive Op
  | load (b : Bool)
  | use
  | release
  deriving Repr,DecidableEq

def flag (b : Bool) := if b then digits "12202122121202020" else digits "21212121212200"

def mark : Option Bool → Trace
  | none => pulse
  | some b => flag b

def Op.input : Op → Bool → Option Bool
  | .load _, _ => none
  | _, b => some b

def Op.output : Op → Bool → Option Bool
  | .load d, _ => some d
  | .use, b => some b
  | .release, _ => none

def Op.span : Op → Nat
  | .load _ => 328
  | .use => 481
  | .release => 199

def Op.shift : Op → Nat
  | .load _ => 2
  | .use => 4
  | .release => 1

def Op.age : Op → Bool → Nat
  | .load _, _ => 230
  | .use, b => 344+29*b.toNat
  | .release, _ => 144

def Op.start : Op → Nat
  | .load false => 0x1bd968b4a37b2d16946f65a2d28decb45a51bd968873e2daf00c8e2f16c191c5e2d83238bc084ea2c8
  | .load true => 0x1bd968b4a37b2d16946f65a2d28decb4439f16d780647178b60c8e2f16c191c5e2d83238bc084ea2c8
  | .use => 0x179a3c9e12f34793c25e68f2784bcd1e4f0979a3c9dc9a7f6e190ba6d3db2174da7b642e9b4f6c85d373385a4a206f65a21cf8b6bc03238bc084ea2c8
  | .release => 0x3238bc5b0647178b60c8e2f16c191c5e2d83238bc084ea2c8

def Op.tick (o : Op) (q : Carry) (x : Nat) :=
  (x ^^^ ((x <<< 1) ||| (x <<< 2) ||| (if q=hot then 3 else if q=warm then 1 else 0))) % 2^o.span

def Op.phase (o : Op) : Nat → Nat
  | 0 => o.start
  | p+1 => o.tick (clock p) (o.phase p)

def Op.word (o : Op) (p : Nat) := o.phase (p%29)

def Slot (x : Row) (n p : Nat) (o : Op) :=
  ∀j : Nat,j<o.span → x (-↑(n+j:Nat))=(o.word p).testBit j

def Stack (x : Row) (n p : Nat) : List Op → Prop
  | [] => True
  | o::v => Slot x n p o ∧ Stack x (n+o.span) (p+o.shift) v

structure Signal (x : Row) (n p t : Nat) (b : Option Bool) : Prop where
  aligned : (p+t)%29=0
  prior : ∀r<t,trit x n r=clock (p+r)
  active : Shows (frame x t) n (mark b)

def wait (o : Op) (b : Bool) := (List.range (o.age b)).map (fun r => clock (o.shift+r))
def report (o : Op) (b : Bool) := wait o b ++ mark (o.output b)

theorem cycle (o : Op) : o.phase 29=o.start := by
  cases o with
  | load b => cases b <;> decide +kernel
  | _ => decide +kernel

theorem tip (o : Op) : ∀u : Fin 29,
    Growth.triple ((o.phase u.val).testBit (o.span-2)) ((o.phase u.val).testBit (o.span-1))=
      clock (u.val+o.shift) := by
  cases o with
  | load b => cases b <;> decide +kernel
  | _ => decide +kernel

end Rule30.LampStop.Carrier29.Pair
