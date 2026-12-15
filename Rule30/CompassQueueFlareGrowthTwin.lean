import Rule30.CompassQueueFlareTwinCode
import Rule30.CompassQueueFlareGrowthTerminalRun

/-! The first two bits are absent from the controller. For total
length three modulo four it accepts a nonzero sum. Otherwise it
accepts sum two. A second test uses only the remaining suffix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Twin
open Pulse (Word)
open Classify (Seen test)
open ForwardLoom.Switch (applyTo Command build)
open ForwardLoom.Switch.Twin (value)
open CTS (next)
open Prefix (alarm)

def gate (u : Word) : Command
  | .first => .first
  | .second => .third
  | .third => if u.length%4=1 then .first else .third

def script (u : Word) := gate u :: Wires.commands (false::false::u)
def ops (u : Word) := build (script u)
def code := ForwardLoom.Switch.Twin.code ops
def hit (b c : Bool) (u : Word) :=
  (if u.length%4=1 then b=true ∨ c=true else b=true ∧ c=true) ∨ test (false::false::u)

def supported (u : Word) :=
  u.length%4=1 ∨ (u.length%4=2 ∧ (Seen 0 2 u ↔ Seen 1 2 u))

variable (b c : Bool) (u : Word)

theorem letters : (ops u).length=4*(u.length+3) := by
  rw [ops,ForwardLoom.Switch.length,script,List.length_cons,Wires.size]
  simp

theorem enough : ForwardLoom.Switch.Twin.Enough (ops u) := by
  rw [ForwardLoom.Switch.Twin.Enough,letters];omega

theorem compiled : (ops u).foldl ForwardLoom.Switch.act (value b c)=.first ↔ hit b c u := by
  rw [ops,ForwardLoom.Switch.effect,script,List.foldl_cons,applyTo]
  cases b <;> cases c <;> by_cases e : u.length%4=1 <;>
    simp [value,gate,hit,e,Terminal.sticky,Wires.choice]

theorem detector : alarm.eventually (code.row (b::c::u)) ↔ hit b c u := by
  rw [code,ForwardLoom.Switch.Twin.detected _ _ _ _ (enough u),compiled]

theorem sound (h : hit b c u) : Halts next target.marked (begin (b::c::u)) := by
  rw [Classify.language]
  have a : (u.length+1+1)%4=(u.length%4+2)%4 := by omega
  rcases show u.length%4=0 ∨ u.length%4=1 ∨ u.length%4=2 ∨ u.length%4=3 by omega with e|e|e|e <;>
    cases b <;> cases c <;> simp [hit,test,a,e,Seen] at h ⊢ <;> first | exact h | exact h.imp id And.left | exact h.imp id And.right

theorem exact (e : supported u) :
    Halts next target.marked (begin (b::c::u)) ↔ alarm.eventually (code.row (b::c::u)) := by
  rw [detector]
  refine ⟨?_,sound b c u⟩
  rw [Classify.language]
  have a : (u.length+1+1)%4=(u.length%4+2)%4 := by omega
  rcases e with e|⟨e,g⟩
  · cases b <;> cases c <;> simp [hit,test,a,e,Seen]
  cases b <;> cases c <;> simp [hit,test,a,e,Seen,g]

theorem positive (h : hit b c u) :
    first (code.row (b::c::u)) (21736*(u.length+3)+36) := by
  have g := (ForwardLoom.Switch.Twin.report _ b c (enough u)).1 ((compiled ..).mpr h)
  rw [letters,show 5434*(4*(u.length+3))+36=21736*(u.length+3)+36 by omega] at g
  rw [code,ForwardLoom.Switch.Twin.encoded]
  exact g

theorem safe (w : Word) (h : ¬Halts next target.marked (begin w)) :
    ¬alarm.eventually (code.row w) := by
  have g : ¬alarm.eventually (code.row [false,false]) := by
    rw [detector]
    simp [hit,test,Seen]
  match w with
  | [] => exact g
  | [x] =>
    rintro a
    have d : ¬alarm.eventually (code.row [true,false]) := by
      rw [detector]
      simp [hit,test,Seen]
    cases x
    · exact g a
    exact d a
  | x::y::v => exact fun a => h (sound x y v ((detector ..).mp a))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth.Twin
