import Rule30.LampStopCarrier29Arrival

/-! The phase-58 divider and the 293-ray recurring western carrier. -/
namespace Rule30.LampStop.Carrier29.Rim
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


/-- The awake suffix after each of the five passive zero fields. -/
def stage : Nat → Trace
  | 0 => digits "2121"
  | 1 => digits "21212121212200020201221200"
  | 2 => digits "21212121212200020201221200202020122121221200121212121212"
  | 3 => digits "2121212121220002020122120020202012212122120012121212121202000021221212212121212"
  | 4 => digits "2121212121220002020122120020202012212122120012121212121202000021221212212121212012202021201222121220"
  | 5 => digits "2121212121220002020122120020202012212122120012121212121202000021221212212121212012202021201222121220012120021222201222012"
  | _ => []

def mode (t : Nat) : Carry := ((digits "0020212212121222020122021212202020202121212121212121212020")[t%58]?).getD cold
def march (p t : Nat) := (List.range t).map (fun i => mode (p+i))
def burst (b : Bool) := if b then digits "12212002020201220121212002121" else digits "202122012202001212020012121"
def short := (burst true).take 1

inductive Plate where
  | divider
  | cell
  | twice
  deriving Repr,DecidableEq

def Plate.span : Plate → Nat
  | .divider => 1835
  | .cell => 293
  | .twice => 586

def Plate.shift : Plate → Nat
  | .divider => 4
  | .cell => 9
  | .twice => 18

def Plate.start : Plate → Nat
  | .divider => 0x65c9a728e9e311e83508befc2b0697e62ad9b501b64e2957c9cbf3d74d8b432519aa51292919891c5fa3483cd041107bc83d49674efba87c1503484bd9afc84335ac673ed426616c50b55c816788027d2b46d89611a79ea2fec147a64364d17215f1b67b96bb95b0d7c2cff6103c9f47d5560a422a98b2c29b476bb0bdff4bef195ded56497b55f8a08ab5bf59930406e087fc852a4d5a0807cc8b3f5b92eb20a582656cec52905afdaa9d63efb1d4d846597a40357f1721e7fd8dadfaaf73f883a1a7e6129d8b062988d3b64caa44ba4753437b2d10e7c5b5e0191c5e2d83238bc084ea2c8
  | .cell => 0x151228c6af13fec41218d45eb4003bdf35d733d1329533ad923df18154df0be806948d7b75
  | .twice => 0x5d6fe313c3b80f035f2f1de89c4f4aeb364ec6a22d84f90ce3d9b8cebde6083bbeec15db751228c6af13fec41218d45eb4003bdf35d733d1329533ad923df18154df0be806948d7b75

def Plate.input : Plate → Nat → Carry
  | .divider => clock
  | _ => mode

def Plate.tick (o : Plate) (q : Carry) (x : Nat) :=
  (x ^^^ ((x <<< 1) ||| (x <<< 2) ||| (if q=hot then 3 else if q=warm then 1 else 0))) % 2^o.span

def Plate.phase (o : Plate) : Nat → Nat
  | 0 => o.start
  | p+1 => o.tick (o.input p) (o.phase p)

def Plate.word (o : Plate) (p : Nat) := o.phase (p%58)

def Slot (x : Row) (n p : Nat) (o : Plate) :=
  ∀j : Nat,j<o.span → x (-↑(n+j:Nat))=(o.word p).testBit j

def pulses (b : Bool) := (if b then (List.range 29).map clock else []) ++ stage 5
def dividerOut (b : Bool) := march 4 1446 ++ burst b

def runUp (i : Nat) := (List.range 488).map (fun r => clock (5+r)) ++ stage (i+1)

theorem cycle (o : Plate) : o.phase 58=o.start := by
  cases o <;> decide +kernel

theorem tip (o : Plate) : ∀u : Fin 58,
    Growth.triple ((o.phase u.val).testBit (o.span-2)) ((o.phase u.val).testBit (o.span-1))=
      mode (u.val+o.shift) := by
  cases o <;> decide +kernel

theorem extend : ∀i : Fin 293,
    Plate.twice.start.testBit (293+i.val)=(Plate.cell.word 9).testBit i.val := by
  decide +kernel

end Rule30.LampStop.Carrier29.Rim
