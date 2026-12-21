import Rule30.BobbinRelayRailTwinQuartetStream
import Rule30.BobbinRelayRailTwinQuartetSync

/-!
Clocked changes of interface. Input and output delays need not use
the same residue. Each transfer preserves the entire quotient and
exposes the requested continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 16000

def Card.Sends (g : Card) (d : Nat) (u : Marks) (e : Nat) (v : Marks) :=
  ∃r : Route, valid g.clock v r g.bits d pulse u=true ∧
    width r=g.span ∧ d+gain r=g.time+e

theorem Card.transfer {g : Card} {x s : Tape} {n i d e : Nat} {u v : Marks}
    (z : g.Sends d u e v)
    (rot : Rule30.LampStop.Quint.Digit.Rotation g.clock g.time (past g.clock g.time))
    (h : Holds x n pulse (15*i+d) u) (a : drop x n=g.slot s) :
    Holds (steps x g.time) (n+g.span) pulse (15*i+e) v ∧
    drop (steps x g.time) (n+g.span)=s := by
  obtain ⟨r,p,l,k⟩ := z
  obtain ⟨w,t⟩ := Stage.unpack a
  have f := advance (k:=i) p h (by rw [l];exact w)
  rw [l,show 15*i+d+gain r=g.time+(15*i+e) by omega] at f
  obtain ⟨m,hm,b⟩ := f
  obtain ⟨y,o⟩ := rot.shift b
  exact ⟨⟨m,hm,y⟩,by rw [Repeat.before,o,t,Repeat.packed]⟩

namespace Port
def enter : Card where
  bits := 0x5c7830a4c3bf8545c760
  span := 81
  time := 48
  clock := digits "212121210212020"
  stable := by constructor <;> first | (apply steady <;> decide +kernel) | decide +kernel

def pair : Card where
  bits := 0x3d40c45f0a8b8f0615261df
  span := 92
  time := 76
  clock := digits "202121212102120"
  stable := by constructor <;> first | (apply steady <;> decide +kernel) | decide +kernel

def single : Card where
  bits := 0x9a9944cf949eaecf280f5d4de0
  span := 105
  time := 89
  clock := digits "202021212121021"
  stable := by constructor <;> first | (apply steady <;> decide +kernel) | decide +kernel

def both : Label → Bool
  | .a | .c => true
  | _ => false

def exceptB : Label → Bool
  | .b => false
  | _ => true

theorem enterClock :
    Rule30.LampStop.Quint.Digit.Rotation enter.clock enter.time (past enter.clock enter.time) := by
  constructor <;> decide +kernel

theorem pairClock :
    Rule30.LampStop.Quint.Digit.Rotation pair.clock pair.time (past pair.clock pair.time) := by
  constructor <;> decide +kernel

theorem singleClock :
    Rule30.LampStop.Quint.Digit.Rotation single.clock single.time (past single.clock single.time) := by
  constructor <;> decide +kernel

end Port
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
