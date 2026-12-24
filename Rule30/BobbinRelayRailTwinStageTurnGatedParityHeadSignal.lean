import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadPass

/-!
At marker offset 28 the first packet covers both low digits of the half adder.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def line (p : Bool) :=
  if p then [48,49,46,43,44,45,42,41,42,43,42,43,40,39,40]
  else [41,42,43,44,45,42,41,42,43,44,43,44,45,46,47]

def front (p : Bool) := if p then 46 else 39

variable {x : Tape} {n : Nat} {p c : Bool} {y : Row} {l : Int}

theorem waiting (e : 2≤n) (d : drop x n=strip p)
    (m : Future x n pulse.reverse) : Covered x n p 15 := by
  rw [show 15=(line p).length by cases p <;> rfl]
  apply known (w:=packed p) (a:=pulse.reverse) e (by cases p <;> decide)
  · rw [d]
    exact outside _ _
  · rw [d]
    exact low p
  · exact m
  cases p <;> decide +kernel

theorem nearing (h : Parity.Ready x n p c) : Covered x n p 28 := by
  obtain ⟨e,d,m⟩ := h
  rw [show 28=(line p++(line (!p)).take 13).length by cases p <;> rfl]
  apply known (w:=packed p) (a:=lead c) e (by cases p <;> decide)
  · rw [d]
    exact outside _ _
  · rw [d]
    exact low p
  · exact m
  cases p <;> cases c <;> decide +kernel

theorem detected (h : Parity.Ready x n p c) (r : Frame (steps x 28) n p y l) :
    Packet y (l-↑(front p)) p c := by
  have z : Bound (steps x 28) n p (picture p c 28) := by
    have q := extended h 28
    rw [show (p ^^ odd 28)=p by cases p <;> rfl] at q
    exact ⟨fun i u => q i (by omega),bound h (by decide),h.1⟩
  apply accepted z r
  cases p <;> cases c <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
