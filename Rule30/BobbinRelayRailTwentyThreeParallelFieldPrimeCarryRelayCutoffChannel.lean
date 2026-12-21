import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffData

/-!
A 62-ray plate accepts label two, preserves the score, and
connects a weighted count directly to the long marker. All
reference preparations depend only on the baseline fee and cutoff.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

def bridge : List Tile := [2,0,0]

private def route : List Hop := [
  ⟨2,[(14,digits "2212012122012122")],digits "1222"⟩,
  ⟨0,[],digits "20021220002020"⟩,
  ⟨1,[],digits "20020201222"⟩]

theorem bridge_ok : Trio.Panel (pattern 2) (register false) (tape bridge) 62 3 :=
  verify (ts:=bridge) (gs:=route) (by decide +kernel)

def install (j : Nat) (s : Tape) :=
  tape bridge (reserve (j+3) (Thirty.entrance s))

theorem channel (hn : 2≤n) (h : Weight.State x n (j+i) 2)
    (d : drop x n=install j s) :
    Horizon.Seen (steps x (12*(j+976))) (n+18886) (12*i+2100) (Thirty.withTail i Thirty.marker) ∧
      drop (steps x (12*(j+976))) (n+18886)=s := by
  unfold install at d
  have r := Weight.cross bridge_ok hn h d
  rw [show j+i+3=j+3+i by omega] at r
  have launch : Running x (n+62) (j+3+i) false := ⟨r.1,r.2⟩
  have start : drop (steps x (12*(j+3))) (n+62)=Thirty.entrance s := by
    rw [Repeat.before,show trace _ _ _=_ from launch.pulses.split.1,bridge_ok.after d,
      reserve,stack,Repeat.packed]
  have q := Thirty.receive (by omega) launch.delay start
  rw [←steps_add,Nat.add_assoc,show 12*(j+3)+11676=12*(j+976) by omega] at q
  exact q

namespace Terminal
variable {c : Terminal}

def delay (c : Terminal) (j k : Nat) := 12*(j+976)+c.ticks k
def stock (c : Terminal) (j k : Nat) := install j (c.launch k)

theorem Works.drive (a : c.Works k) (hn : 2≤n) (h : Weight.State x n (j+i) 2)
    (d : drop x n=c.stock j k) :
    Window (steps x (c.delay j k)) (n+18886) c.width (c.atScore k i).testBit := by
  obtain ⟨q,y⟩ := channel hn h d
  rw [delay,steps_add]
  exact a.read a.safe q (fun r _ => congrFun y r)

end Terminal

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
