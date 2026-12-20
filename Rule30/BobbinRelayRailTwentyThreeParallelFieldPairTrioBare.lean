import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioEcho
import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoKeep

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A zero pin four ticks earlier than the gate at the next reset.
The cell is the first ray of the receiving stock itself.
After release, the entire four-pulse counter remains available.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Words
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet (fence)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (gathered)

def Stored (x : Tape) (n j : Nat) := Future x n ((stack (4*j)).reverse++fence)

def handoff (s : Tape) := prefixTape Echo.route (reserve 14 s)

private theorem roll (s : Tape) :
    handoff s=Echo.delay (fillTrace (stack 4) s) := by
  have q : reserve 18 (fillTrace (stack 4) s)=reserve 14 s := by
    rw [show 18=14+4 from rfl,←Five.Lever.sameReserve,show reserve 4 (fillTrace (stack 4) s)=s from Repeat.unpacked _ _]
  rw [handoff,Echo.delay,q]

theorem raw (hn : 2≤n) (h : Stored x n i) (d : drop x n=handoff s) :
    steps x 216 (n+278)=(s 0 ^^ decide (i=0)) := by
  have a : fillTrace (stack 4) s 0=s 0 := by
    have g := Five.Lever.Fast.front 4 (fillTrace (stack 4) s)
    rw [reserve,Repeat.unpacked] at g
    exact g.symm
  rw [roll] at d
  cases i with
  | zero =>
    have q := (Echo.under hn (show Future x n fence from h) d).2
    have e := congrFun q 0
    rw [drop,Nat.add_zero,complement,a] at e
    simpa using e
  | succ i =>
    have q := (Echo.active hn h d).2
    have e := congrFun q 0
    rw [drop,Nat.add_zero,a] at e
    simpa using e

theorem zeroKeep (hn : 2≤n) (h : Stored x n i) (d : drop x n=Echo.Keep.load s) :
    steps x 216 (n+278)=decide (i=0) ∧
    Stored (steps x 408) (n+632) i ∧ drop (steps x 408) (n+632)=s := by
  have a := raw (s:=Reset.setup s) hn h d
  rw [show Reset.setup s 0=false from rfl,Bool.false_xor] at a
  exact ⟨a,Echo.Keep.recover hn h d⟩

theorem expose (hn : 2≤n) (h : Stored x n i) (d : drop x n=handoff s) :
    Running (steps x 168) (n+278) (4*i) true ∧ drop (steps x 168) (n+278)=s := by
  obtain ⟨g,q⟩ := Echo.issue hn h (d.trans (roll s))
  have z : Running x (n+278) (14+4*i) true := by
    refine ⟨g,⟨?_⟩⟩
    rw [show Echo.pair=Field.register true++Echo.pair.drop 12 by rfl] at q
    apply gathered
    intro j l
    have e := Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.sample q (t:=j) (by simp;omega)
    rw [List.getElem_append_left l] at e
    exact e
  have e : drop x (n+278)=reserve 14 s := by rw [←Echo.length];exact Field.endStock d
  have f : trace (steps x 168) (n+278) 168=stack 14 := g.split.1
  exact ⟨z.delay,by rw [Repeat.before,f,e,reserve,Repeat.packed]⟩

variable {u v : Nat} {t : Bool}

def checked (r u v : Nat) (t : Bool) (s : Tape) :=
  choose r u v t (Reset.setup (Echo.Keep.load s))

theorem check (hn : 2≤n) (h : Running x n (4*i) b) (d : drop x n=checked r u v t s) :
    let m := r+u+v
    let j := i+select u v b
    Running (steps x (duration m)) (n+rays m) (4*j) (b ^^ t) ∧
    steps x (duration m+456) (n+rays m+632)=decide (j=0) ∧
    Stored (steps x (duration m+648)) (n+rays m+986) j ∧
    drop (steps x (duration m+648)) (n+rays m+986)=s := by
  rw [checked] at d
  obtain ⟨g,a⟩ := act hn h d
  obtain ⟨p,q⟩ := Reset.convert (by omega) g a
  obtain ⟨f,z⟩ := zeroKeep (by omega) p q
  dsimp only
  rw [show 456=240+216 from rfl,show 648=240+408 from rfl,
    ←Nat.add_assoc (duration _) 240,←Nat.add_assoc (duration _) 240,
    steps_add,steps_add,steps_add]
  exact ⟨g,f,z⟩

end Words

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
