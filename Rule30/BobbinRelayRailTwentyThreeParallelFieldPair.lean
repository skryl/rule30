import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteMixedStock

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two independent register bits carried by four distinct boundary traces. Every generator has exactly 83 rays and 56 ticks. The two-bit launcher has a single bit in the ordinary header and a second bit in a common eight-ray extension.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Link


abbrev Bits := Bool × Bool
abbrev Table := Bits → Bits

inductive Gate where
  | read | turn | cycle | merge
  deriving DecidableEq, Repr

def label : Bits → Trace
  | (false, false) => token 2
  | (false, true) => token 1
  | (true, false) => token 3
  | (true, true) => token 0

def Gate.update : Gate → Table
  | .read,v => v
  | .turn, (false, false) => (false, true)
  | .turn, (false, true) => (true, true)
  | .turn, (true, false) => (false, false)
  | .turn, (true, true) => (true, false)
  | .cycle, (false, false) => (true, false)
  | .cycle, (false, true) => (false, false)
  | .cycle, (true, false) => (false, true)
  | .cycle, (true, true) => (true, true)
  | .merge, (false, false) => (false, true)
  | .merge, (false, true) => (true, true)
  | .merge, (true, false) => (true, false)
  | .merge, (true, true) => (true, true)

def Gate.head : Gate → Nat
  | .read => 0x47f
  | .turn => 0xb8c
  | .cycle => 0x1ff6
  | .merge => 0x14f

def Gate.prior : Gate → Trace
  | .read => (digits "02012201").reverse
  | .turn => (digits "12122201").reverse
  | .cycle => (digits "20000121").reverse
  | .merge => (digits "00212220").reverse

def Gate.middle : Gate → Bits → Trace
  | .read, (false, false) => digits "22012201212"
  | .read, (false, true) => digits "22012200121200"
  | .read, (true, false) => digits "2222212122"
  | .read, (true, true) => digits "2202121212"
  | .turn, (false, false) => digits "220122120200"
  | .turn, (false, true) => digits "2202121212221212"
  | .turn, (true, false) => digits "220012120"
  | .turn, (true, true) => digits "2121212120"
  | .cycle, (false, false) => digits "201220202020"
  | .cycle, (false, true) => digits "20122001220122"
  | .cycle, (true, false) => digits "202001212020"
  | .cycle, (true, true) => digits "21200212"
  | .merge, (false, false) => digits "2020020212212"
  | .merge, (false, true) => digits "2020202001220"
  | .merge, (true, false) => digits "20012121212"
  | .merge, (true, true) => digits "2122001220"

def bootMiddle : Bits → Trace
  | (false, false) => digits "2020001212002"
  | (false, true) => digits "2020000212212121212"
  | (true, false) => digits "21212012121212"
  | (true, true) => digits "212120021221200212"

def bridge := parse "00000"
def bootBridge := parse "000000"

def Gate.load (a : Gate) (s : Tape) :=
  Rec.concat a.head.testBit 13 (Repeat.unscan a.prior (prefixTape bridge (reserve 4 s)))

def bootHead (b : Bool) := 0xbb+4*b.toNat
def bootPrior := (digits "21").reverse
def bootLoad (b : Bool) (s : Tape) :=
  Rec.concat (bootHead b).testBit 8
    (Repeat.unscan bootPrior (prefixTape bootBridge (reserve 5 s)))

theorem Gate.check (a : Gate) (p : Bits) :
    examine 11 a.head [] (label p) (a.prior.reverse ++ a.middle p)=true := by
  obtain ⟨b,h⟩ := p
  cases a <;> cases b <;> cases h <;> decide +kernel

theorem bootCheck (p : Bits) :
    examine 6 (bootHead p.1) [] (register p.2) (bootPrior.reverse ++ bootMiddle p)=true := by
  obtain ⟨b,h⟩ := p
  cases b <;> cases h <;> decide +kernel

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
