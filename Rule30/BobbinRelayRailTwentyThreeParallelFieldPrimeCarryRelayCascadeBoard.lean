import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeInput
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionLayout

/-!
After any finite series of tests a final signed program runs
on periodic stock. The stock has period 5,850 and the opposite
background is zero, independently of the inputs and all programs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

def supply (r : α → Bool) (w : Block α) := Motion.stream (Motion.Input.code w) (Motion.Input.data r w) 0
def lastTape (r : α → Bool) (w : Block α) :=
  tape Motion.forward (Motion.action (Motion.Input.code w) (Motion.Input.data r w) 0)

theorem finalLatch (r : α → Bool) (w : Block α) : supply r w=tape latch (lastTape r w) :=
  Motion.latchAt _ _ _

theorem lane_append (r : α → Bool) (p : Point) (u v : Program α) (s : Tape) :
    lane r p (u++v) s=lane r p u (lane r (finish p u) v s) := by
  induction u generalizing p with
  | nil => rfl
  | cons w u ih => simp only [List.cons_append,lane,finish,ih]

namespace Header

def initial (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) :=
  steps (h.feed r (lane r h.point v (supply r w))) 2
def board (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) :=
  RingScan.row (h.initial r v w)
def left (h : Header α) (v : Program α) (w : Block α) :=
  (finish h.point v).wall+5850*w.length

theorem east (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) (z : Int) (e : 0<z) :
    h.board r v w z=false := RingScan.blank _ _ e

theorem negative (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) (i : Nat) :
    h.board r v w (-↑i)=h.initial r v w i := by
  rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (i:Int).toNat=i by omega]

theorem ahead (h : Header α) (r : α → Bool) (u v : Program α) (w : Block α) :
    drop (h.initial r (u++v) w) (finish h.point u).wall=
      fillTrace Switch.two (lane r (finish h.point u) v (supply r w)) := by
  have q := (Point.cost h.point u).2
  rw [initial,lane_append,←Nat.add_sub_of_le q,Rec.split,h.tail]
  exact (Patch.all h.point u).past r _

theorem compact (h : Header α) (r : α → Bool) (v : Program α) (w : Block α)
    (i : Nat) (e : i<h.pins.length) :
    h.board r v w (-↑(Flag.Stem.width h.formula+(232*i+21):Nat))=
      Positive.load r (Start.lookup h.pins i) := by
  rw [negative,initial,feed,Head.card _ _ _ _ _ _ e (by decide),if_pos rfl]

theorem pin (h : Header α) (r : α → Bool) (u v : Program α) (w q : Block α)
    (j : Nat) (e : j<q.length) :
    h.board r (u++q::v) w (-↑((finish h.point u).wall+(5850*j+1323):Nat))=
      Positive.load r q[j].2 := by
  rw [negative]
  exact (congrFun (h.ahead r u (q::v) w) (5850*j+1323)).trans (literal r q _ _ e)

theorem aligned (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) (j : Nat) :
    h.board r v w (-↑((finish h.point v).wall+j:Nat))=
      Motion.Input.board r [] [] w (-↑(Flag.wall ([] : Tally.Program α) []+j:Nat)) := by
  have q := h.ahead r v [] w
  rw [List.append_nil] at q
  rw [negative,Motion.Input.board,RingScan.row,if_neg (by omega),Int.neg_neg,
    show (↑(Flag.wall ([] : Tally.Program α) []+j:Nat):Int).toNat=
      Flag.wall ([] : Tally.Program α) []+j by omega]
  exact (congrFun q j).trans (congrFun (Motion.Input.tail r [] [] w) j).symm

theorem west (h : Header α) (r : α → Bool) (v : Program α) (w : Block α) (k : Nat) :
    h.board r v w (-↑(h.left v w+k:Nat))=Motion.Input.wallpaper k := by
  rw [left,Nat.add_assoc,aligned,←Nat.add_assoc]
  exact Motion.Input.westSide _ _ _ _ _

end Header

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
