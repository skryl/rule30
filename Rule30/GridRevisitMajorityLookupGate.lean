import Rule30.GridRevisitMajorityScriptPins

/-!
Two literal-pin commands preserve the quotient of the count by two. The first loads one bit into the marker, the second computes the OR of that marker and a fresh operand.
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

namespace Lookup
variable {p v : List Op} {u : Input} {m c : Nat}

def left : Bool → List Tile
  | false => [.b,.b,.a]
  | true => [.b,.a,.b,.a,.b]

def right : Bool → List Tile
  | false => [.pin false,.a,.pin false,.a,.a,.a,.b,.a]
  | true => [.b,.a,.pin false,.a,.a,.a,.a]

def tiles (g a : Bool) := left g ++ [.pin a] ++ right g
def load (g a : Bool) := assemble (tiles g a)
def output (g a b : Bool) := (g && b) || a
def offset (g : Bool) := if g then 105 else 71

theorem span (g a : Bool) : Logic.span (tiles g a)=246 := by cases g <;> rfl

private def path : Bool → Bool → Bool → List Hop
  | false,false,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "2002020001220122"⟩,
    ⟨1, [], digits "202121212121212"⟩,
    ⟨2, digits "2212012122012222202120122", digits "2002121212220"⟩,
    ⟨2, digits "2212012122012212002122120", digits "20020200020212212"⟩,
    ⟨1, [], digits "2021212201220122"⟩,
    ⟨2, digits "221201212201222212000012200212", digits "200202002122001220122"⟩,
    ⟨1, [], digits "20212122202121222"⟩,
    ⟨1, [], digits "122002121221212"⟩,
    ⟨0, [], digits "2002122000202012200212"⟩,
    ⟨1, [], digits "2002122000202012221212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,false,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200212200020201222"⟩,
    ⟨1, [], digits "2002020122212122"⟩,
    ⟨2, digits "2212012122012202120122201220", digits "20012201220122002120"⟩,
    ⟨2, digits "2212012122012212000012121201212", digits "20020200212200121220"⟩,
    ⟨1, [], digits "20212122202121221212"⟩,
    ⟨2, digits "22120121220122221201222012121212", digits "20020201220121200202"⟩,
    ⟨1, [], digits "20212122012201220"⟩,
    ⟨1, [], digits "122000202020202"⟩,
    ⟨0, [], digits "2002122000202012221212"⟩,
    ⟨1, [], digits "2002122000202012220201"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,true,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "2002020001220122"⟩,
    ⟨1, [], digits "202121212121212"⟩,
    ⟨2, digits "2002122012202002122212012202", digits "20020202021220"⟩,
    ⟨2, digits "221201212201220212020012", digits "2001220200202020"⟩,
    ⟨1, [], digits "20020212121200"⟩,
    ⟨2, digits "2212012122012202121212120", digits "200122020212"⟩,
    ⟨1, [], digits "200202020"⟩,
    ⟨1, [], digits "2021220"⟩,
    ⟨1, [], digits "12222"⟩,
    ⟨1, [], digits "12222"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200212200020201222"⟩,
    ⟨1, [], digits "2002020122212122"⟩,
    ⟨2, digits "2002122012202002020001220200202", digits "202121212120200212"⟩,
    ⟨2, digits "22120121220122222021201220202", digits "200212121222021212"⟩,
    ⟨1, [], digits "2002020202020200"⟩,
    ⟨2, digits "221201212201220212020012120", digits "2001220200202020"⟩,
    ⟨1, [], digits "20020212121200"⟩,
    ⟨1, [], digits "2020202020"⟩,
    ⟨1, [], digits "122212122"⟩,
    ⟨1, [], digits "122212122120"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,false,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "20212121212"⟩,
    ⟨1, [], digits "200212221201220"⟩,
    ⟨1, [], digits "2002020202122"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨2, digits "2212012122012202120121200", digits "2001220122012"⟩,
    ⟨1, [], digits "2002122012212002"⟩,
    ⟨1, [], digits "200212200212212"⟩,
    ⟨2, digits "2212012122012212002122120122", digits "20020200020212212"⟩,
    ⟨1, [], digits "2021212201220122"⟩,
    ⟨1, [], digits "122000202020202"⟩,
    ⟨0, [], digits "2002122000202012221212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,false,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200202012221212"⟩,
    ⟨1, [], digits "2002020001220200202"⟩,
    ⟨1, [], digits "202121212120200212"⟩,
    ⟨1, [], digits "20021222120122020212"⟩,
    ⟨2, digits "221201212201221201212212020202020", digits "2002122001212220202120"⟩,
    ⟨1, [], digits "2002122001220122020020"⟩,
    ⟨1, [], digits "20020200212200212212"⟩,
    ⟨2, digits "2212012122012202121212121212121212", digits "200122020212012121212"⟩,
    ⟨1, [], digits "200202020212121200"⟩,
    ⟨1, [], digits "20212201212121222"⟩,
    ⟨1, [], digits "1222220212012212"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true,false => [
    ⟨1, [], digits "2002020001220"⟩,
    ⟨1, [], digits "20212121212"⟩,
    ⟨1, [], digits "200212221201220"⟩,
    ⟨1, [], digits "2002020202122"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨2, digits "2002122012202002020001212120", digits "202121212201212"⟩,
    ⟨1, [], digits "200212221201220122"⟩,
    ⟨1, [], digits "2002020202122020"⟩,
    ⟨2, digits "221201212201220212020012200", digits "2001220200202020"⟩,
    ⟨1, [], digits "20020212121200"⟩,
    ⟨1, [], digits "2020202020"⟩,
    ⟨1, [], digits "122212122"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true,true => [
    ⟨1, [], digits "20021220002020122"⟩,
    ⟨1, [], digits "200202012221212"⟩,
    ⟨1, [], digits "2002020001220200202"⟩,
    ⟨1, [], digits "202121212120200212"⟩,
    ⟨1, [], digits "20021222120122020212"⟩,
    ⟨2, digits "200212201220200212201220212012121212", digits "2002122012212002121221"⟩,
    ⟨2, [], digits "202121212012"⟩,
    ⟨1, [], digits "122021220"⟩,
    ⟨1, digits "22120121212020202120", digits "2002122000212212002122"⟩,
    ⟨1, [], digits "20020201220021221212"⟩,
    ⟨1, [], digits "202121220002122202"⟩,
    ⟨1, [], digits "1220012200012200"⟩,
    ⟨0, [], digits "200212200020"⟩]

theorem panel (g a b : Bool) :
    Panel (tag (!b)) (tag (!(output g a b))) (load g a) 246 14 := by
  have e : valid (tag (!(output g a b))) (tag (!b)) (tiles g a) (path g a b)=true ∧
      weight (path g a b)=14 := by
    cases g <;> cases a <;> cases b <;> decide +kernel
  rw [←e.2,←span g a]
  exact verify e.1

variable {g : Bool}

theorem pass (hn : 2≤n) (h : Running x n i b) (d : drop x n=load g a s) :
    Running x (n+246) (i+14) (output g a b) ∧ drop x (n+246)=s := by
  have u : Running x n i (!(!b)) := by simpa
  simpa only [Bool.not_not] using transmit (panel g a b) hn u d

theorem layout (g a : Bool) : Prefix (load g a) 246 := by
  rw [←span g a];exact append _

theorem switch (p : Prefix w n) (e : 2≤n) (g a alt : Bool) (s : Tape) :
    steps (w (load g a s)) 8=
      RingScan.replace (steps (w (load g alt s)) 8) (n+offset g) a := by
  let t := assemble (right g) s
  have h := p.thenDo (append (left g))
  have z : 2≤n+Logic.span (left g) := by omega
  rw [show n+offset g=n+Logic.span (left g)+17 by cases g <;> rfl]
  cases g <;> exact one (s:=t) (b:=alt) (d:=a) z
    (h.endAt (Tile.place (.pin alt) t)) (h.same _ _)
    (h.endAt (Tile.place (.pin a) t))

def update (g a : Bool) (k : Nat) := 2*(k/2)+(output g a (bit k)).toNat

def command (g : Bool) : Op where
  law := fun _ _ => True
  next := update g
  stock := load g
  pin := offset g
  fits := by cases g <;> decide
  clear := by intro a s;cases g <;> rfl
  fixed := layout g
  literal := fun p e => switch p e g
  move := by
    intro x s n c k a hn h d _
    obtain ⟨u,p⟩ := pass hn h d
    have z := held u
    rw [show number ((2*c+k)/2+14) (output g a (bit (2*c+k)))=2*(c+14)+update g a k by
      unfold number update bit;rw [show (2*c+k)%2=k%2 by omega];omega] at z
    exact ⟨z,p⟩

def set := command false
def join := command true

theorem laws (k : Nat) (a : Bool) :
    set.next a k=2*(k/2)+a.toNat ∧ join.next a k=2*(k/2)+(bit k || a).toNat := by
  simp [set,join,command,update,output]

end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
