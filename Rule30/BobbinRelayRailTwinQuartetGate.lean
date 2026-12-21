import Rule30.BobbinRelayRailTwinQuartetPass
import Rule30.LampStopQuintDigitDown

/-!
Four writable states after an unbounded pulse count. All four
markers start at phase ten. The third marker has two possible
endings. Both must work for the next instruction. The third
instruction produces one extra pulse on label D alone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

inductive Label where
  | a | b | c | d
  deriving DecidableEq, Repr

def marks : Label → Marks
  | .a => [digits "02020202002"]
  | .b => [digits "020012122012121212"]
  | .c => [digits "020202122121",digits "020202122202"]
  | .d => [digits "020012202121221212"]

def AtLabel (x : Tape) (n i : Nat) (j : Label) :=
  Holds x n pulse (15*i+10) (marks j)

inductive Op where
  | swap | turn | carry | merge
  deriving DecidableEq, Repr

def Op.bits : Op → Nat
  | .swap => 0xc2a2e3c185261df
  | .turn => 0x31026b696234dfd31026b696234dfd31026bfa5961901eb87ca4f503117
  | .carry =>
    0xf5767901eb87ca4f5767901eb87ca4f5767901eb87ca4f5767901eb87ca4f56d9e501eae1f2f76fb8760c2930efe15171e0c2930efe15171d830a8b8ec1854971a81bfa633bf1feb7105805261d830a8b8ec185261df
  | .merge => 0xd2c469bfa6204d6d2c469bfa6204d6d2c51a6da3dd9e501eb87ca4f503117

def Op.span : Op → Nat
  | .swap => 60
  | .turn => 235
  | .carry => 690
  | .merge => 244

def Op.time : Op → Nat
  | .swap => 45
  | .turn => 176
  | .carry => 511
  | .merge => 182

def Op.clock : Op → Trace
  | .swap => pulse
  | .turn => digits "021202021212121"
  | .carry => digits "202121212102120"
  | .merge => digits "021212121021202"

def Op.next : Op → Label → Label
  | .swap, .a => .a
  | .swap, .b => .d
  | .swap, .c => .c
  | .swap, .d => .b
  | .turn, .a => .c
  | .turn, .b => .d
  | .turn, .c => .b
  | .turn, .d => .a
  | .carry, .a => .d
  | .carry, .b => .c
  | .carry, .c => .a
  | .carry, .d => .b
  | .merge, .a => .b
  | .merge, .b => .a
  | .merge, .c => .b
  | .merge, .d => .c

def Op.plus : Op → Label → Nat
  | .carry, .d => 1
  | _, _ => 0

def Op.history (g : Op) := past g.clock g.time

def Op.slot (g : Op) (s : Tape) :=
  Rec.concat g.bits.testBit g.span (Repeat.unscan g.history s)

def Op.OK (g : Op) (j : Label) :=
  ∃u : Route, valid g.clock (marks (g.next j)) u g.bits 10 pulse (marks j)=true ∧
    width u=g.span ∧ gain u=g.time+15*g.plus j

theorem Op.rotation (g : Op) : Rule30.LampStop.Quint.Digit.Rotation g.clock g.time g.history := by
  cases g <;> constructor <;> decide +kernel

variable {x s : Tape} {n i : Nat} {j : Label} {g : Op}

theorem Op.use (e : g.OK j) (h : AtLabel x n i j) (d : drop x n=g.slot s) :
    AtLabel (steps x g.time) (n+g.span) (i+g.plus j) (g.next j) ∧
    drop (steps x g.time) (n+g.span)=s := by
  obtain ⟨u,p,l,r⟩ := e
  obtain ⟨w,t⟩ := Stage.unpack d
  have a := advance (k:=i) p h (by rw [l];exact w)
  rw [l,r,show 15*i+10+(g.time+15*g.plus j)=g.time+(15*(i+g.plus j)+10) by omega] at a
  obtain ⟨m,hm,b⟩ := a
  obtain ⟨z,v⟩ := g.rotation.shift b
  exact ⟨⟨m,hm,z⟩,by rw [Repeat.before,v,t,Repeat.packed]⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
