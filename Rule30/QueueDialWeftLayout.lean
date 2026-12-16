import Rule30.QueueDialLeadResult
import Rule30.BobbinLaceMarkResult

/-! An equality switch on the fourth-turn Bobbin marker. The installation uses only width, literal inputs and the original five-rule program. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000


def index (u : Pairs) := Lace.Mark.index u.length
def rank (u : Pairs) := index u+1
def size (u : Pairs) := 2^Lace.Mark.width u.length
def pace (u : Pairs) := Seal.period bob (Lace.Mark.input u)
def unit (u : Pairs) := pace u*2^index u
def blocks (u : Pairs) := 4*size u/143+2
def cycles (u : Pairs) := unit u*blocks u
def delay (u : Pairs) := 143*cycles u
def station (u : Pairs) := Lead.station u (cycles u) 0
def place (u : Pairs) := Lead.pin (station u)
def anchor (u : Pairs) := Lead.anchor (station u)
def opening (u : Pairs) := delay u+Lead.cost u
def launch (u : Pairs) := opening u+28
def due (u : Pairs) := opening u+Lead.due (station u)
def layout (u : Pairs) := Lead.layout bob (Lace.Mark.input u) u (cycles u) 0
def encode := Seal.encode (fun w => layout (decode w))
def row (u : Pairs) := encode.row (flatten u)
def tape (u : Pairs) (j : Nat) := steps (Lace.Mark.input u) j
def visit (u : Pairs) (j : Nat) := (layout u).visit j
def alarm (u : Pairs) := ∃t,double (trace (row u) 2) t
def probe (u : Pairs) := (layout u).join (Lead.changed (layout u).stage u (station u))

variable (u : Pairs)

theorem installed : row u=(layout u).board := by
  rw [row,encode,Seal.encoded,QueueVeto.Clash.original]

theorem inverse : row u=(layout u).rewind := by
  rw [installed];symm
  apply Seal.Layout.inverse
  change pace u ∣ 143*(pace u*2^index u*blocks u)
  rw [Nat.mul_assoc (pace u),Nat.mul_left_comm]
  exact Nat.dvd_mul_right _ _

theorem length : (Lace.Mark.input u).length=450*u.length+166 := by
  rw [Lace.Mark.input,ForwardLoom.Bobbin.Fifo.load.length,(Lace.Mark.encoded u).1];omega

theorem dimensions (v : Pairs) (l : u.length=v.length) :
    pace u=pace v ∧ delay u=delay v ∧ place u=place v ∧ due u=due v := by
  have e : pace u=pace v := by
    unfold pace Seal.period Seal.order Seal.radius Seal.width
    rw [length,length,l]
  have f : cycles u=cycles v := by unfold cycles unit blocks size index;rw [e,l]
  refine ⟨e,by unfold delay;rw [f],?_,?_⟩
  · unfold place station Lead.station;rw [f,l]
  unfold due opening delay Lead.cost station Lead.station;rw [f,l]

theorem exactDate (j : Nat) :
    visit u j=pace u*(age j (tape u j)-age 0 (Lace.Mark.input u)) := rfl

theorem large : 0<pace u ∧ index u≤unit u ∧ 143*unit u≤delay u := by
  have p : 0<pace u := Nat.two_pow_pos _
  have a : index u<2^index u := Nat.lt_two_pow_self
  have b : 2^index u≤unit u := Nat.le_mul_of_pos_left _ p
  exact ⟨p,by omega,Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by unfold blocks;omega))⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
