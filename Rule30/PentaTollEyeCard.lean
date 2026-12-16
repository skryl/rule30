import Rule30.PentaTollEyeFlight
import Rule30.PentaTollStationPin

/-! A periodic program can select the open eastern entrance
on some turns and ordinary protected return on the others.
Both use the same launch, detector coordinates and duration. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.Two.Feedback hiding period
open Five (State Held)
open Station (Mode)
open Chart (Pair Label)
open Rule30.HiddenTile.Holly.Home (period)
open Routing.Op (Pins)
set_option Elab.async false

structure Card where
  mode : Mode
  dest : Label
  openEye : Bool

def socket (m : Mode) : Mode := if m=.entry then .report else m
def addr (m : Mode) (p : Pair) := (socket m).addr p

theorem silent (m : Mode) (p : Pair) : (socket m).pin p=false := by
  cases m <;> rfl

theorem echoes (m : Mode) (p : Pair) : (socket m).echo p=m.echo p := by
  cases m <;> rfl

theorem closed (m : Mode) (g : m≠.entry) (p : Pair) : addr m p=m.addr p := by
  simp [addr,socket,g]

def Takes (x y : Row) (s : Five.State) : Prop :=
  Toll.Boarding x y s ∨ ∃q,s=launchState q ∧ Boarding x y q

namespace Card

def control (c : Card) : Station.Card := ⟨socket c.mode,c.dest,false⟩
def slot (c : Card) := c.control.slot
def load (c : Card) (y : Row) :=
  c.slot.load (gate (if c.openEye then flight y else Toll.flight y))

variable {x y : Row} {n : Nat} {c : Card} {p : Pair}

theorem carries (c : Card) (p : Pair) : Carries c.slot (addr c.mode p) (c.dest p) :=
  Station.Card.ordinary (c:=c.control) (p:=p) (silent c.mode p)

theorem tap (g : Held x (c.load y) (addr c.mode p)) :
    x (-1)=false ∧ run x 8 (-1)=c.mode.echo p := by
  let z := c.control.endTape (gate (if c.openEye then flight y else Toll.flight y))
  have v : Held x (Control.Dense.load ((socket c.mode).list false) z)
      ((socket c.mode).addr p) := g
  rw [←silent c.mode p] at v
  have a := Mode.header (m:=socket c.mode) (p:=p) v
  rw [silent,echoes] at a
  exact ⟨a.1,a.2.1⟩

theorem openPass (g : Held x (c.load y) (addr c.mode p))
    (h : c.openEye=true) {q : Bool} (d : c.dest p=launchState q) :
    Takes (drift x 10270 (-4740)) y (c.dest p) ∧
    Held (run x period) y (state q (channel x)) := by
  rw [load,if_pos h] at g
  have a := c.carries p (y:=gate (flight y)) g
  rw [d] at a
  have b := egress (y:=flight y) a
  rw [more] at b
  exact ⟨Or.inr ⟨q,d,b⟩,arrival b⟩

theorem shutPass (g : Held x (c.load y) (addr c.mode p))
    (h : c.openEye=false) :
    Takes (drift x 10270 (-4740)) y (c.dest p) ∧
    Held (run x period) y (c.dest p) := by
  rw [load,h,if_neg (by decide)] at g
  exact ⟨Or.inl (Carries.launch (c.carries p) g),Carries.round (c.carries p) g⟩

theorem same (c : Card) (g : Pins x n y) : Pins (c.load x) (69537+n) (c.load y) := by
  rw [load,load]
  cases c.openEye
  · exact Toll.same c.slot g
  rw [if_pos rfl,if_pos rfl,show 69537+n=14912+(98+(54527+n)) by omega]
  exact c.slot.guard (gatePins (guard g))

end Card
end Rule30.Penta.Toll.Eye
