import Rule30.QueueDialWeftBounds

/-! During a genuine marker write a westbound decision traverses every moving ray in the strip, including exactly the rightmost head distinction. -/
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
set_option maxHeartbeats 150000


def contact (u : Pairs) (m : Nat) := launch u+Surge.cross m
def cell (u : Pairs) (m : Nat) := anchor u-↑m+↑(Surge.cross m)
def value (u : Pairs) (m : Nat) := run (row u) (contact u m) (cell u m)
def altered (u : Pairs) (m : Nat) := Flare.Copy.flip (run (row u) (contact u m)) (cell u m)
def column (u : Pairs) (m : Nat) :=
  splice (trace (row u) 2) (trace (altered u m) 2) (contact u m)
def report (u : Pairs) (m : Nat) := due u+11*Surge.shift m

variable (u : Pairs) (m : Nat)

theorem date (l : 156≤m) (b : m≤gap u) :
    visit u (index u)<delay u ∧ delay u≤opening u ∧ opening u<contact u m ∧
      (sameBits u=true → contact u m<visit u (rank u)) := by
  refine ⟨opened u,by unfold opening;omega,by unfold contact launch;omega,?_⟩
  intro h
  have e := within u h
  have z := Surge.earlier m (by omega)
  unfold contact;omega

theorem location (m : Nat) :
    cell u m=tap u+↑(contact u m)+(↑(gap u)-(m:Int)) := by
  have a : anchor u=ray u+↑(gap u) := (enough u).2.2.1
  unfold ray at a
  unfold cell contact;omega

theorem headCell : cell u (gap u)=tap u+↑(contact u (gap u)) := by
  rw [location];omega

theorem literal (l : 156≤m) : value u m=sameBits u := by
  cases h : sameBits u
  · have y := Surge.earlier m (by omega)
    have p := base u
    rw [value,contact,blocked u h _ _ (by unfold cell;omega)]
    rw [Flare.same (j:=47+40*↑(Surge.cross m)-↑m) (by unfold cell;omega)]
    exact Surge.low m (by omega)
  rw [value,contact,run_add]
  exact Surge.high ((route u).2.1 h).2.2 _ (by omega)

theorem read (l : 156≤m) :
    ∃v,tape u (index u)=value u m::v ∧
      tape u (rank u)=if value u m then v++[false] else v := by
  rw [literal u m l]
  exact Lace.Mark.writing u

theorem placement (l : 156≤m) (b : m≤gap u) :
    65≤cell u m ∧ cell u m+50<anchor u+10 ∧
    Surge.phaseAt (m%78)%143=(38+cell u m+39*↑(contact u m))%143 ∧
    (report u m:Int)=↑(contact u m)+↑(Surge.delay m)+17+2*(cell u m-↑(Surge.distance m)-9) := by
  have f : anchor u=ray u+↑(gap u) := (enough u).2.2.1
  have r : 65<ray u := (enough u).2.2.2
  have p := base u
  obtain ⟨e,_,_,q,a,c⟩ := Surge.response m l
  unfold report due Lead.due contact cell
  unfold anchor Lead.anchor Lead.pin launch at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
