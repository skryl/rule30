import Rule30.GridRevisitMajorityLookupGate

/-!
The selected table bit can be changed by a one-cell intervention at its first contact. These panels certify the extended marker and the unaltered part of the following command.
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

open Ripple (history)
namespace Edge

def wide (b : Bool) := if b then digits "200212200020" else digits "20020201222121"
def reply (b : Bool) := if b then digits "20020200121212" else digits "2020212"
def lag (b : Bool) := if b then 1 else 2
def tail (a : Bool) := (tiles true a).tail
def back (a : Bool) := assemble (tail a)

theorem split (a : Bool) (s : Tape) : load true a s=Rec.concat (Field.raw true).testBit 20 (back a s) := rfl

private def before : Bool → Bool → List Hop
  | false,false => [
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
    ⟨1, [], digits "20020201222121"⟩]
  | false,true => [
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
    ⟨1, [], digits "20020201222121"⟩]
  | true,false => [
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
  | true,true => [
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
private def after : Bool → Bool → List Hop
  | false,false => [
    ⟨1, [], digits "122020"⟩,
    ⟨1, [], digits "12221200"⟩,
    ⟨0, [], digits "20021220002020202"⟩,
    ⟨1, [], digits "2002122000202012221212"⟩,
    ⟨2, digits "2212012122012212002020202021200212", digits "2002020012120001220122"⟩,
    ⟨1, [], digits "2002020012202020200121"⟩,
    ⟨1, [], digits "202121212121212121200"⟩,
    ⟨2, digits "22120121220122222021201220202020", digits "20021212122202121220"⟩,
    ⟨1, [], digits "2002020202020200"⟩,
    ⟨1, [], digits "2021220121212"⟩,
    ⟨1, [], digits "1222220212012"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true => [
    ⟨1, [], digits "20212121220122"⟩,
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
  | true,false => [
    ⟨1, [], digits "122020"⟩,
    ⟨1, [], digits "12221200"⟩,
    ⟨0, [], digits "20021220002020202"⟩,
    ⟨1, [], digits "2002122000202012221212"⟩,
    ⟨2, digits "2002122012202002122000202012220201220", digits "2002020122212122221200"⟩,
    ⟨1, [], digits "2002020001220200202020"⟩,
    ⟨1, [], digits "2021212121202002120"⟩,
    ⟨2, digits "22120121220122222021201220202", digits "200212121222021212"⟩,
    ⟨1, [], digits "2002020202020200"⟩,
    ⟨1, [], digits "2021220121212"⟩,
    ⟨1, [], digits "1222220212012"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true => [
    ⟨1, [], digits "20212121220122"⟩,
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

theorem send (a b : Bool) : Panel (Field.register b) (wide a) (load false a) 246 14 := by
  have r : valid (wide a) (Field.register b) (tiles false a) (before a b)=true ∧
      weight (before a b)=14 := by cases a <;> cases b <;> decide +kernel
  rw [←span false a,←r.2]
  exact verify r.1

theorem receive (a b : Bool) :
    Panel (reply b) (Field.register (!b || a)) (back a) 226 (14-lag b) := by
  have e : valid (Field.register (!b || a)) (reply b) (tail a) (after a b)=true ∧
      weight (after a b)=14-lag b := by cases a <;> cases b <;> decide +kernel
  rw [←show Logic.span (tail a)=226 from rfl,←e.2]
  exact verify e.1

theorem launch (hn : 2≤n) (h : Running x n i b) (d : drop x n=load false a s) :
    let y:=steps x (12*(i+14))
    Mark y (n+246) (wide a) ∧ drop y (n+246)=fillTrace (stack (i+14)) s := by
  have g := send a b
  have e : drop (steps x (12*i)) n=load false a (fillTrace (stack i) s) := by
    rw [Repeat.before,show trace _ _ _=stack i from h.pulses,d,g.shift]
  obtain ⟨q,t⟩ := g.issue hn h.mark e
  have r : Distance x (n+246) (i+14) := by
    have u := g.through h.pulses e
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
      show trace _ _ _=_ from q,show trace _ _ _=_ from u,Nat.add_comm i,←append_train]
  exact ⟨by rw [Nat.mul_add,steps_add];exact t,
    by rw [Repeat.before,show trace _ _ _=stack _ from r,g.after d]⟩

end Edge
end Lookup
end Signed

end Rule30.Grid.Revisit.Majority
