import Rule30.GridRevisitMajorityCounter

/-!
A generated parity selects a fresh operand. When it matches the command, a low literal earns two. Both commands preserve every prior pulse and the low digit.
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

namespace Reward

def left : Bool → List Tile
  | false => [.b]
  | true => [.b,.a]

def right : Bool → List Tile
  | false => [.b,.pin false,.b,.a,.a,.pin false,.a,.a,.a,.a]
  | true => [.b,.pin false,.a,.pin false,.b,.a,.a,.a,.a]

def tiles (want a : Bool) := left want ++ [.pin a] ++ right want
def load (want a : Bool) := assemble (tiles want a)
def bonus (want a b : Bool) := (b==want) && !a
def gain (want a b : Bool) := 14+(bonus want a b).toNat
def offset (want : Bool) := if want then 51 else 37

theorem span (want a : Bool) : Logic.span (tiles want a)=246 := by cases want <;> rfl

private def trail : Bool → Bool → Bool → List Hop
  | false,false,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨2, digits "2212012122012202120122120", digits "20012201220122012"⟩,
    ⟨1, [], digits "200212201221200212212"⟩,
    ⟨3, digits "2212012122012212012122001212020012", digits "21201221212"⟩,
    ⟨1, [], digits "2001220122012"⟩,
    ⟨1, [], digits "200121202020"⟩,
    ⟨1, [], digits "2020202020"⟩,
    ⟨2, digits "221201212201222121222", digits "200121212002"⟩,
    ⟨1, [], digits "20202020202"⟩,
    ⟨1, [], digits "1222121220"⟩,
    ⟨0, [], digits "20021220002020201220"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,false,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨2, digits "221201212201221200202020202", digits "200202001212000"⟩,
    ⟨1, [], digits "200202001220202020"⟩,
    ⟨2, digits "221201212201220212122120021212", digits "2001220122012200212"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨1, [], digits "200212200212212000202"⟩,
    ⟨1, [], digits "20020200020202012212"⟩,
    ⟨2, digits "2212012122012202120121200202020012", digits "2001220122012121212121"⟩,
    ⟨1, [], digits "200121202020202001220"⟩,
    ⟨1, [], digits "202020202001212020"⟩,
    ⟨1, [], digits "122212122212122"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨2, digits "2002122012202002020001220122", digits "202121212121212"⟩,
    ⟨1, [], digits "2002122212012202"⟩,
    ⟨2, digits "221201212201221201212212020", digits "20021220012122202"⟩,
    ⟨1, [], digits "2002122001220122020"⟩,
    ⟨1, [], digits "200202002122002122"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨2, digits "22120121220122221201222012", digits "200202012201212"⟩,
    ⟨1, [], digits "202121220122"⟩,
    ⟨1, [], digits "122000202"⟩,
    ⟨0, [], digits "200212200020201222"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,true,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨2, digits "200212201220200212200020201222", digits "2002020122212122"⟩,
    ⟨1, [], digits "2002020001220200202"⟩,
    ⟨2, digits "2212012122012202120122120122020", digits "2001220122012201220"⟩,
    ⟨1, [], digits "200212201221200212212"⟩,
    ⟨1, [], digits "200212200212212000"⟩,
    ⟨1, [], digits "200202000202020122"⟩,
    ⟨2, digits "2212012122012202120121200202020", digits "200122012201212121212"⟩,
    ⟨1, [], digits "20012120202020200"⟩,
    ⟨1, [], digits "2020202020012120"⟩,
    ⟨1, [], digits "122212122212122"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,false,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "20212121212"⟩,
    ⟨2, digits "221201212201222220212012", digits "2002121212220"⟩,
    ⟨1, [], digits "2002122001220122"⟩,
    ⟨2, digits "221201212201221200212212122", digits "200202000202"⟩,
    ⟨1, [], digits "2021212201220"⟩,
    ⟨2, digits "2212012122012222120000", digits "20020200212"⟩,
    ⟨1, [], digits "200202001212020"⟩,
    ⟨1, [], digits "202121212200"⟩,
    ⟨1, [], digits "1220212212"⟩,
    ⟨0, [], digits "200212200020202021220"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,false,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200202012221212"⟩,
    ⟨2, digits "2212012122012202120122201220", digits "20012201220122002120"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨3, digits "2212012122012212012122001212020012", digits "21201221212"⟩,
    ⟨0, [], digits "200212201221200212212"⟩,
    ⟨3, digits "2212012122012212012122001212020012", digits "21201221212"⟩,
    ⟨1, [], digits "2001220122012"⟩,
    ⟨1, [], digits "200121202020"⟩,
    ⟨1, [], digits "2020202020"⟩,
    ⟨1, [], digits "122212122"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "20212121212"⟩,
    ⟨2, digits "200212201220200212221201220", digits "2002020202122"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨2, digits "2212012122012202120121200", digits "2001220122012"⟩,
    ⟨1, [], digits "200121202020"⟩,
    ⟨2, digits "22120121220122121212212", digits "200202002122"⟩,
    ⟨1, [], digits "200202001212020"⟩,
    ⟨1, [], digits "202121212200"⟩,
    ⟨1, [], digits "1220212212"⟩,
    ⟨0, [], digits "200212200020202021220"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,true,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200202012221212"⟩,
    ⟨2, digits "2002122012202002020001220200202", digits "202121212120200212"⟩,
    ⟨1, [], digits "20021222120122020212"⟩,
    ⟨2, digits "221201212201221201212212020202020", digits "2002122001212220202120"⟩,
    ⟨1, [], digits "20020200212212002122"⟩,
    ⟨2, digits "221201212201220212121212121201220", digits "2001220202120121212121"⟩,
    ⟨1, [], digits "2002122001220122021212"⟩,
    ⟨1, [], digits "200202002122002122020"⟩,
    ⟨1, [], digits "2021212220212121212121"⟩,
    ⟨1, [], digits "122002121221212201220"⟩,
    ⟨0, [], digits "200212200020"⟩]

theorem panel (want a b : Bool) :
    Panel (tag (!b)) (tag (!b)) (load want a) 246 (gain want a b) := by
  have e : valid (tag (!b)) (tag (!b)) (tiles want a) (trail want a b)=true ∧
      weight (trail want a b)=gain want a b := by
    cases want <;> cases a <;> cases b <;> decide +kernel
  rw [←e.2,←span want a]
  exact verify e.1

variable {want : Bool}

theorem pass (hn : 2≤n) (h : Running x n i b) (d : drop x n=load want a s) :
    Running x (n+246) (i+gain want a b) b ∧ drop x (n+246)=s := by
  have u : Running x n i (!(!b)) := by simpa
  simpa only [Bool.not_not] using transmit (panel want a b) hn u d

theorem layout (want a : Bool) : Prefix (load want a) 246 := by
  rw [←span want a];exact append _

theorem switch (p : Prefix w n) (e : 2≤n) (want a alt : Bool) (s : Tape) :
    steps (w (load want a s)) 8=
      RingScan.replace (steps (w (load want alt s)) 8) (n+offset want) a := by
  let t := assemble (right want) s
  have h := p.thenDo (append (left want))
  have g : 2≤n+Logic.span (left want) := by omega
  rw [show n+offset want=n+Logic.span (left want)+17 by cases want <;> rfl]
  cases want <;> exact one (s:=t) (b:=alt) (d:=a) g
    (h.endAt (Tile.place (.pin alt) t)) (h.same _ _)
    (h.endAt (Tile.place (.pin a) t))

def next (want a : Bool) (k : Nat) := k+2*(bonus want a (bit k)).toNat

theorem update (hn : 2≤n) (h : Holds x n k) (d : drop x n=load want a s) :
    Holds x (n+246) (28+next want a k) ∧ drop x (n+246)=s := by
  obtain ⟨r,p⟩ := pass hn h d
  have y := held r
  have z := recover k
  rw [show number (k/2+gain want a (bit k)) (bit k)=28+next want a k by
    unfold number gain next; unfold number at z;omega] at y
  exact ⟨y,p⟩

theorem operate (hn : 2≤n) (h : Holds x n k) (d : drop x n=load want a (reserve 14 s)) :
    Holds (steps x 168) (n+246) (next want a k) ∧ drop (steps x 168) (n+246)=s := by
  obtain ⟨r,p⟩ := update hn h d
  have e := delay (j:=14) r p
  rw [reserve,Repeat.packed] at e
  exact e

end Reward
end Signed

end Rule30.Grid.Revisit.Majority
