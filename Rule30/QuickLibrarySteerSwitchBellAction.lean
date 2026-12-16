import Rule30.QuickLibrarySteerSwitchBellClock

namespace Rule30.Quick.Seven.Library.Steer.Switch.Bell
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue

/-! A list of diagnostics. Each action either leaves its
instruction alone or changes one physical cell at that frame.
The ordinary control vector is fixed independently of these edits. -/

variable {x : Row} {j : Int} {s b : Bool} {v : List Op} {g : Gate}

theorem Board.pin (h : Board x j (g.op b::v) s) : x (site g j)=g.raw b := by
  have p := Switch.pin g b b s
  rw [site,←h.instruction _ p.2.1,p.2.2.1]

theorem Board.change (h : Board x j (g.op b::v) s) (c : Bool) :
    Board (setPin x j g c) j (g.op c::v) s := by
  have a := Switch.pin g c b s
  constructor
  · intro i l
    rw [setPin,layout,splice]
    by_cases e : i=site g j
    · subst i
      unfold site
      rw [if_pos rfl,if_neg (by omega),stencil,if_pos (by omega),
        show (j-9+↑g.key-(j-9)).toNat=g.key by omega,a.2.2.1]
    rw [if_neg e,h.west _ l,layout,splice,rewrite g b c j i e]
  intro i l
  rw [setPin,if_neg (by unfold site;omega),h.east _ l]

theorem Board.gate (h : Board x j (g.op b::v) s) (c : Bool) :
    Board (run (setPin x j g c) 81) (j-30) v (g.value s c) := by
  rw [←(Switch.pin g c b s).1]
  exact (h.change c).next

inductive Action where
  | fixed (o : Op)
  | input (g : Gate) (before after : Bool)

def Action.raw : Action → Op
  | .fixed o => o
  | .input g b _ => g.op b

def Action.sent : Action → Op
  | .fixed o => o
  | .input g _ c => g.op c

def Action.issue : Action → Row → Int → Row
  | .fixed _,x,_ => x
  | .input g _ c,x,j => setPin x j g c

theorem Action.bounded (a : Action) (x : Row) (j i : Int) (l : j<i) :
    a.issue x j i=x i := by
  cases a with
  | fixed => rfl
  | input g b c =>
    have e := (Switch.pin g b c false).2.1
    rw [issue,setPin,if_neg (by unfold site;omega)]

theorem Action.board (a : Action) (h : Board x j (a.raw::v) s) :
    Board (a.issue x j) j (a.sent::v) s := by
  cases a with
  | fixed => exact h
  | input g b c => exact Board.change (g:=g) (b:=b) h c

def movie : List Action → Row → Int → Nat → Bool
  | [],x,_,t => run x t 2
  | a::u,x,j,t =>
    let z := a.issue x j
    if t<81 then run z t 2 else movie u (run z 81) (j-30) (t-81)

def horizon (v : List Action) (t : Nat) := t+period v.length
def dest (v : List Action) (j : Int) := j-30*↑v.length-1

theorem full {v : List Action} {t : Nat}
    (h : Board (run x t) j (v.map Action.raw) s) :
    Port (run x (horizon v t)) (dest v j) := by
  have e := h.result.1
  simp only [List.length_map,←run_add] at e
  exact e

end Rule30.Quick.Seven.Library.Steer.Switch.Bell
