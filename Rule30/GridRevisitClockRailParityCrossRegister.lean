import Rule30.GridRevisitClockRailParityCrossField
import Rule30.GridRevisitClockRailParityCrossPass
import Rule30.GridRevisitClockRailParityCrossDrain

/-!
Two raw records form a signed unit command on the rear count.
The first can add one, the second can subtract one. Both expose
the incoming emptiness on a raw pair. A front of arbitrary length
survives, with a fixed offset common to every command.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Register

inductive Op where
  | up | down | hold
  deriving DecidableEq

def Op.inc (o : Op) := decide (o=.up)
def Op.dec (o : Op) := decide (o=.down)
def Op.act (o : Op) (v : Nat) := v+o.inc.toNat-o.dec.toNat
def Op.safe (o : Op) (v : Nat) := o.dec.toNat≤v+o.inc.toNat
def Op.slot (o : Op) (s : Tape) :=
  Pass.cell.field o.inc (Drain.cell.field o.dec s)

theorem meaning (v : Nat) :
    Op.up.act v=v+1 ∧ Op.hold.act v=v ∧ Op.down.act v=v-1 ∧
    (Op.down.safe v ↔ 0<v) := by
  simp [Op.act,Op.safe,Op.inc,Op.dec,Bool.toNat]
  omega

variable {x s : Tape} {n i j : Nat} {o : Op}

theorem command (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=o.slot s)
    (p : o.safe j) :
    Joint (passes x 517) (n+4275) (i+229+1) (o.act j) false ∧
    drop (passes x 517) (n+4275)=s := by
  have e : j+Pass.cell.middleGain o.inc=j+o.inc.toNat+Pass.cell.endGain := by
    change j+Pass.credit o.inc=j+o.inc.toNat+8
    cases o <;> simp [Op.inc,Pass.credit,Bool.toNat] <;> omega
  obtain ⟨v,u⟩ := Pass.cell.carry hn h d e
  have g : j+o.inc.toNat+Drain.cell.middleGain o.dec=o.act j+Drain.cell.endGain := by
    change j+o.inc.toNat+Drain.credit o.dec=o.act j+13
    cases o <;> simp [Op.act,Op.inc,Op.dec,Drain.credit,Op.safe,Bool.toNat] at * <;> omega
  have z := Drain.cell.carry (by omega) v u g
  rw [←passes_add] at z
  exact z

theorem read (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=o.slot s) :
    passes x 89 (n+771)=(j != 0) ∧
    passes x 89 (n+772)=(o.inc ^^ (j != 0)) := by
  refine ⟨?_,Pass.cell.mismatch hn h d⟩
  have v := Pass.cell.value hn h d
  change (state (passes x Pass.cell.before.length) (n+Pass.cell.width)).bit=_
  rw [v]
  cases (j != 0) <;> rfl

theorem afterAdd (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=o.slot s) :
    passes x 315 (n+2813)=(j+o.inc.toNat != 0) ∧
    passes x 315 (n+2814)=(o.dec ^^ (j+o.inc.toNat != 0)) := by
  have e : j+Pass.cell.middleGain o.inc=j+o.inc.toNat+Pass.cell.endGain := by
    change j+Pass.credit o.inc=j+o.inc.toNat+8
    cases o <;> simp [Op.inc,Pass.credit,Bool.toNat] <;> omega
  obtain ⟨v,u⟩ := Pass.cell.carry hn h d e
  rw [show (315:Nat)=Pass.cell.shift+101 by rfl,passes_add]
  refine ⟨?_,Drain.cell.mismatch (by omega) v u⟩
  have a := Drain.cell.value (by omega) v u
  change (state (passes (passes x Pass.cell.shift) Drain.cell.before.length)
    (n+Pass.cell.size+Drain.cell.width)).bit=_
  rw [a]
  cases (j+o.inc.toNat != 0) <;> rfl

end Register

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
