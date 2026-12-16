import Rule30.PentaTollDevice
import Rule30.PentaTollPeriod

/-! Each operation reads a single physical command bit and the
actual register. Any binary truth table fits the same duration.
The five-state interface preserves both operands in four distinct
packets before applying the requested function. -/
namespace Rule30.Penta.Toll.Binary
open Rule30.Two.Feedback hiding period
open Five (Device Held)
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

abbrev Function := Bool → Bool → Bool
abbrev Op := Bool × Function
def state (d : Bool) : Five.State := if d then 2 else 3
def pair (a : Five.State) := (decide (a=0 ∨ a=4), decide (a=3 ∨ a=4))
def gateMap (f : Function) (a : Five.State) := state (f (pair a).1 (pair a).2)
def idle := Device.keys [0,0,0,0,0,0]
def use (a : Op) (b : Device) := (Device.ask a.1).seq ((Device.map (gateMap a.2)).seq b)
def value (d : Bool) (a : Op) := a.2 d a.1
def flip (a : Op) : Op := (!a.1,a.2)
def make : List Op → Device
  | [] => idle
  | a::w => use a (make w)

theorem marked (d : Bool) : state d=2 ↔ d=true := by cases d <;> decide

theorem decoded (b d : Bool) : pair (Five.act b (state d))=(d,b) := by
  cases b <;> cases d <;> decide

theorem identity (s : Five.State) : idle.action s=s := by
  rw [idle,(Device.keys_law _).2]
  decide +revert +kernel

theorem cost (w : List Op) : (make w).cost=13*w.length+12 := by
  induction w with
  | nil => rw [make,idle,(Device.keys_law _).1];rfl
  | cons a w ih =>
    rw [make,use,Device.cost_seq,Device.cost_seq,Device.cost_map,ih,List.length_cons]
    have q : (Device.ask a.1).cost=3 := rfl
    omega

theorem process (w : List Op) (d : Bool) : (make w).action (state d)=state (w.foldl value d) := by
  induction w generalizing d with
  | nil => exact identity _
  | cons a w ih =>
    rw [make,use,Device.apply_seq,Device.apply_seq,Device.apply_map,List.foldl_cons]
    change (make w).action (gateMap a.2 (Five.act a.1 (state d)))=_
    rw [gateMap,decoded]
    exact ih _

theorem register {x y : Row} {d : Bool} (h : Held x y (state d)) :
    x 3=d ∧ x 5=(!d) := by
  exact ⟨(h.data 3 (by decide)).symm.trans (by cases d <;> decide),
    (h.data 5 (by decide)).symm.trans (by cases d <;> decide)⟩

theorem packet {x y : Row} {b d : Bool} (h : Held x y (Five.act b (state d))) :
    x 3=(!b) ∧ x 4=b ∧ x 7=(b==d) := by
  exact ⟨(h.data 3 (by decide)).symm.trans (by cases b <;> cases d <;> decide),
    (h.data 4 (by decide)).symm.trans (by cases b <;> cases d <;> decide),
    (h.data 7 (by decide)).symm.trans (by cases b <;> cases d <;> decide)⟩

end Rule30.Penta.Toll.Binary
