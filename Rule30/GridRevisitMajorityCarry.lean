import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicXor
import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoOrbit

/-!
One literal can add to or subtract from a running natural number.
The low digit is the marker. All higher digits stay in the Q count.
Both commands use 246 rays and have the same nominal gain of 14 pulses.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Twin.Stage
open Field.Pair.Trio
open Field.Pair.Trio.Logic
set_option exponentiation.threshold 2048

namespace Signed

variable {x s : Tape} {w : Tape → Tape} {n i j k : Nat} {b neg a : Bool}

def head : Bool → List Tile
  | false => [.b,.a,.pin false,.b,.pin false]
  | true => [.b,.b,.b,.a]

def tail : Bool → List Tile
  | false => [.pin false,.a,.a,.a,.a]
  | true => [.b,.a,.a,.pin false,.a,.a,.a,.a]

def tiles (neg a : Bool) := head neg ++ [.pin a] ++ tail neg
def load (neg a : Bool) := assemble (tiles neg a)
def gain (neg a b : Bool) := if neg then 14 - (!b && a).toNat else 14 + (b && a).toNat
def offset (neg : Bool) := if neg then 91 else 139

theorem span (neg a : Bool) : Logic.span (tiles neg a)=246 := by cases neg <;> rfl

private def path : Bool → Bool → Bool → List Hop
  | false,false,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "20212121212"⟩,
    ⟨2, digits "221201212201222220212012", digits "2002121212220"⟩,
    ⟨1, [], digits "2002122001220122"⟩,
    ⟨2, digits "221201212201221200212212122", digits "200202000202"⟩,
    ⟨2, digits "2212012122012202120121200", digits "2001220122012"⟩,
    ⟨2, digits "22120121220122120000121212", digits "20020200212200"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "2002122000202012200212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,false,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200202012221212"⟩,
    ⟨2, digits "2212012122012202120122201220", digits "20012201220122002120"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨3, digits "2212012122012212012122001212020012", digits "21201221212"⟩,
    ⟨2, digits "2212012122012122121200", digits "12221200212"⟩,
    ⟨1, digits "221201212120202122120", digits "2002122000212212000122"⟩,
    ⟨1, [], digits "2002020122002122120"⟩,
    ⟨1, [], digits "2021212200021222"⟩,
    ⟨1, [], digits "12200122000"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "20212121212"⟩,
    ⟨2, digits "221201212201222220212012", digits "2002121212220"⟩,
    ⟨1, [], digits "2002122001220122"⟩,
    ⟨2, digits "221201212201221200212212122", digits "200202000202"⟩,
    ⟨2, digits "2002122012202002020001212120", digits "202121212201212"⟩,
    ⟨2, digits "221201212201222220212012120", digits "20021212122201220"⟩,
    ⟨1, [], digits "20020202021201212"⟩,
    ⟨1, [], digits "20212201212120"⟩,
    ⟨1, [], digits "12222202120122"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200202012221212"⟩,
    ⟨2, digits "2212012122012202120122201220", digits "20012201220122002120"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨3, digits "2212012122012212012122001212020012", digits "21201221212"⟩,
    ⟨2, digits "2002122012202001220122012", digits "200121202020"⟩,
    ⟨2, digits "22120121220122121212212", digits "200202002122"⟩,
    ⟨1, [], digits "2021212220"⟩,
    ⟨1, [], digits "12200212"⟩,
    ⟨0, [], digits "200212200020201220"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,false,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "2002020001220122"⟩,
    ⟨1, [], digits "200202000122012212"⟩,
    ⟨1, [], digits "20212121212121212"⟩,
    ⟨2, digits "22120121220122222021201220202", digits "200212121222021212"⟩,
    ⟨1, [], digits "20021220012201220202"⟩,
    ⟨1, [], digits "200202002122002122"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨2, digits "22120121220122221201222012", digits "200202012201212"⟩,
    ⟨1, [], digits "202121220122"⟩,
    ⟨1, [], digits "122000202"⟩,
    ⟨0, [], digits "200212200020201222"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,false,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200212200020201222"⟩,
    ⟨1, [], digits "20021220002020122202"⟩,
    ⟨1, [], digits "20020201222121222"⟩,
    ⟨2, digits "221201212201220212012220122012", digits "20012201220122002120"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨1, [], digits "200212200212212000202"⟩,
    ⟨1, [], digits "20020200020202012212"⟩,
    ⟨2, digits "2212012122012202120121200202020012", digits "2001220122012121212121"⟩,
    ⟨1, [], digits "200121202020202001220"⟩,
    ⟨1, [], digits "202020202001212020"⟩,
    ⟨1, [], digits "122212122212122"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "2002020001220122"⟩,
    ⟨1, [], digits "200202000122012212"⟩,
    ⟨1, [], digits "20212121212121212"⟩,
    ⟨2, digits "20021220122020021222120122020212", digits "2002020202122001220"⟩,
    ⟨1, [], digits "2002020002021221212200"⟩,
    ⟨1, [], digits "2021212201220122020"⟩,
    ⟨1, [], digits "122000202020202020"⟩,
    ⟨1, digits "221201212120200121202020212212", digits "2002122000212212002021"⟩,
    ⟨1, [], digits "2002020122002122120021"⟩,
    ⟨1, [], digits "202121220002122220212"⟩,
    ⟨1, [], digits "1220012200021221200"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200212200020201222"⟩,
    ⟨1, [], digits "20021220002020122202"⟩,
    ⟨1, [], digits "20020201222121222"⟩,
    ⟨2, digits "2002122012202002020001220200202020", digits "2021212121202002120"⟩,
    ⟨1, [], digits "20021222120122020212"⟩,
    ⟨1, [], digits "2002020202122001220"⟩,
    ⟨1, [], digits "202122012121212122"⟩,
    ⟨2, digits "2212012122012221200212020202020", digits "200121202002121221212"⟩,
    ⟨1, [], digits "202020200020201220"⟩,
    ⟨1, [], digits "1222222120021220"⟩,
    ⟨0, [], digits "2002122000202020012121"⟩,
    ⟨1, [], digits "20020201222"⟩]

theorem panel (neg a b : Bool) :
    Panel (tag (!b)) (tag (!(b ^^ a))) (load neg a) 246 (gain neg a b) := by
  have e : valid (tag (!(b ^^ a))) (tag (!b)) (tiles neg a) (path neg a b)=true ∧
      weight (path neg a b)=gain neg a b := by
    cases neg <;> cases a <;> cases b <;> decide +kernel
  rw [←e.2,←span neg a]
  exact verify e.1

theorem pass (hn : 2≤n) (h : Running x n i b) (d : drop x n=load neg a s) :
    Running x (n+246) (i+gain neg a b) (b ^^ a) ∧ drop x (n+246)=s := by
  have u : Running x n i (!(!b)) := by simpa
  simpa only [Bool.not_not] using transmit (panel neg a b) hn u d

theorem layout (neg a : Bool) : Prefix (load neg a) 246 := by
  rw [←span neg a];exact append _

theorem switch (p : Prefix w n) (e : 2≤n) (neg a alt : Bool) (s : Tape) :
    steps (w (load neg a s)) 8=
      RingScan.replace (steps (w (load neg alt s)) 8) (n+offset neg) a := by
  let t := assemble (tail neg) s
  have h := p.thenDo (append (head neg))
  have g : 2≤n+Logic.span (head neg) := by omega
  rw [show n+offset neg=n+Logic.span (head neg)+17 by cases neg <;> rfl]
  cases neg <;> exact one (s:=t) (b:=alt) (d:=a) g
    (h.endAt (Tile.place (.pin alt) t)) (h.same _ _)
    (h.endAt (Tile.place (.pin a) t))

end Signed

end Rule30.Grid.Revisit.Majority
