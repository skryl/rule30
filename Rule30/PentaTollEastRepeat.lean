import Rule30.PentaTollEastPeriod
import Rule30.PentaTollGate
import Rule30.PentaDelayGate

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 600

/-! Read at site −1 eight ticks into each turn. Erase the
register. Every enabled turn takes a new raw answer from the
east and emits it at the same stationary pin on the next turn. -/


open Two.Feedback.Five (Device)
open HiddenTile.Holly.Home (period)

def suffix := (Device.keys [0,0,0]).seq ((Device.map (fun _ => 2)).seq Gate.pad)
def decoder := (Device.ask false).seq suffix

theorem cost : decoder.cost=779 := by
  rw [decoder,Device.cost_seq,suffix,Device.cost_seq,Device.cost_seq,
    Device.cost_map,show Gate.pad.cost=760 from Gate.padCost,
    show (Device.ask false).cost=3 by rfl,show (Device.keys [0,0,0]).cost=6 by rfl]

theorem erased (a : Two.Feedback.Five.State) : decoder.action a=2 := by
  rw [decoder,Device.apply_seq,suffix,Device.apply_seq,Device.apply_seq,
    Device.apply_map,Gate.unchanged]

def schedule (s : Nat → Bool) : Program := fun i => ofDevice decoder cost (s i) true

theorem every (s : Nat → Bool) {i : Nat} (a : Two.Feedback.Five.State) :
    (schedule s i).action a=2 := erased a

theorem periodic {s : Nat → Bool} {n r : Nat} (h : 0<r) (f : ∀k,n≤k → s (k+r)=s k) :
    Repeats (schedule s) n r := by
  refine ⟨h,?_⟩
  intro k l
  rw [schedule,schedule,f k l]

variable {s : Nat → Bool} {i : Nat} {x : Row} {b : Bool}

theorem signal (h : Held x (supply (schedule s) i) (Delay.phase b)) :
    x 7=b ∧ run x 8 (-1)=b := by
  let p := schedule s i
  let y := supply (schedule s) (i+1)
  let target := Toll.gate (if s i then flight true y else Toll.flight y)
  let z := Two.Feedback.Control.Dense.load suffix.tape (skew (skew (skew target)))
  have e : load p y=Two.Feedback.Five.load [false] z := by
    change load (schedule s i) y=_
    rw [load,schedule,ofDevice]
    dsimp only
    unfold z target
    split <;>
      change Two.Feedback.Control.Dense.load (Two.Feedback.Five.commands false++suffix.tape) _=_ <;>
      rw [Device.tape_append] <;> rfl
  have p1 : Two.Feedback.Five.Live x [false] z (Delay.phase b) :=
    ⟨h.base.trans (by rw [←e];exact assembled _ _),h.data⟩
  exact ⟨Delay.packetBit p1,Delay.output p1⟩

theorem start (u : List Bool) (s : Nat → Bool) (b : Bool) :
    let x := row (schedule s) (Delay.phase b) u
    x 7=b ∧ run x 8 (-1)=b := signal (seed ..)

theorem returnPin {a : Two.Feedback.Five.State} (h : Held x (supply (schedule s) 0) a) (l : s i=true) :
    let t := period*i
    let b := run x (t+69108) 168
    b=(run x (t+69106) 168 && (run x (t+69106) 169 || run x (t+69106) 170)) ∧
      run x (t+period) 7=b ∧ run x (t+period+8) (-1)=b := by
  obtain ⟨_,_,z,v⟩ := listening h (i:=i) l (every (i:=i) s _)
  have e : (schedule s i).direct=true := rfl
  rw [e,show ∀k : Bool, emit true k=Delay.phase k by decide +kernel] at v
  have p := signal v
  rw [←run_add] at p
  exact ⟨z,p⟩

end Rule30.Penta.Toll.East
