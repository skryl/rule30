import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicDeep

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The signed gate, intermediate separator, tally and restart on three markers.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Deep

def trim : Bool → List Tile
  | false => [.a,.a,.a,.pin false,.a,.pin false,.b,.a,.a,.a,.a,.a]
  | true => [.b,.a,.a,.a,.a,.a,.pin false,.b,.a,.a,.a,.a,.a]

def gate (neg value : Bool) : List Tile := .a::.a::.a::.pin value::trim neg
def stop : List Tile := [.pin false,.a,.a,.a,.a,.a]
def reset : List Tile := [.a,.a,.a,.pin false,.a,.a,.pin false,.pin false,.a]
def enter : List Tile := [.a]
def leave : List Tile := [.a,.a,.a]

theorem sizeGate (neg value : Bool) : span (gate neg value)=290 := by cases neg <;> rfl
theorem sizeStop : span stop=104 := rfl
theorem sizeReset : span reset=186 := rfl
theorem sizeEnter : span enter=14 := rfl
theorem sizeLeave : span leave=42 := rfl

private def path : Bool → Bool → Flag → List Hop
  | false,false,.done => [
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨2, digits "2212012122012212002020202020201222", digits "2002020012120001220122"⟩,
    ⟨1, [], digits "202121212200020202"⟩,
    ⟨1, [], digits "1220212212002122"⟩,
    ⟨0, [], digits "2002122000202020212200"⟩,
    ⟨2, digits "2212012122012212002020202020201222", digits "2002020012120001220122"⟩,
    ⟨1, [], digits "202121212200020202"⟩,
    ⟨2, digits "2212012122012222202120122020", digits "2002121212220212"⟩,
    ⟨1, [], digits "200212200122012202"⟩,
    ⟨1, [], digits "200202002122002122"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "2002122000202012200212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,false,.bad => [
    ⟨1, [], digits "20020201222"⟩,
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨1, digits "22120121212020202120", digits "2002122000212212002122"⟩,
    ⟨1, [], digits "20020201220021221212"⟩,
    ⟨1, [], digits "202121220002122202"⟩,
    ⟨1, [], digits "1220012200012200"⟩,
    ⟨1, digits "22120121212020021201212121222", digits "2002122000212212012121"⟩,
    ⟨1, [], digits "20020201220021221200"⟩,
    ⟨2, digits "221201212201220212012120200212", digits "200122012201221212"⟩,
    ⟨1, [], digits "200212201221200202"⟩,
    ⟨1, [], digits "200212200212212"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨1, [], digits "2021212201220"⟩,
    ⟨1, [], digits "122000202020"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,false,.live => [
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨2, digits "2212012122012202120122201220122", digits "20012201220122002120"⟩,
    ⟨1, [], digits "20012120202012222012"⟩,
    ⟨1, [], digits "202020202021212120"⟩,
    ⟨1, [], digits "1222121220122120"⟩,
    ⟨1, digits "22120121212020202122221200", digits "2002122000212212002122"⟩,
    ⟨1, [], digits "20020201220021221212"⟩,
    ⟨2, digits "2212012122012202120121202002120", digits "200122012201221212"⟩,
    ⟨1, [], digits "200212201221200202"⟩,
    ⟨1, [], digits "200212200212212"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨1, [], digits "2021212201220"⟩,
    ⟨1, [], digits "122000202020"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,.done => [
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨2, digits "200212201220200212200020201222121212", digits "2002020122212122201220"⟩,
    ⟨1, [], digits "2021212122012120200"⟩,
    ⟨1, [], digits "1220212212002020"⟩,
    ⟨0, [], digits "2002122000202020212200"⟩,
    ⟨2, digits "2212012122012212002020202020201222", digits "2002020012120001220122"⟩,
    ⟨1, [], digits "202121212200020202"⟩,
    ⟨2, digits "2212012122012222202120122020", digits "2002121212220212"⟩,
    ⟨1, [], digits "200212200122012202"⟩,
    ⟨1, [], digits "200202002122002122"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "2002122000202012200212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,true,.bad => [
    ⟨1, [], digits "20020201222"⟩,
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨1, digits "20021220122012221212222", digits "20021220002020201220"⟩,
    ⟨1, [], digits "2002020122212122012"⟩,
    ⟨1, [], digits "202121212201212"⟩,
    ⟨1, [], digits "122021221200"⟩,
    ⟨1, digits "22120121212020202120122", digits "2002122000212212002122"⟩,
    ⟨1, [], digits "20020201220021221212"⟩,
    ⟨2, digits "2212012122012202120121202002120", digits "200122012201221212"⟩,
    ⟨1, [], digits "200212201221200202"⟩,
    ⟨1, [], digits "200212200212212"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨1, [], digits "2021212201220"⟩,
    ⟨1, [], digits "122000202020"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | false,true,.live => [
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨2, digits "2002122012202002020001220200202020", digits "2021212121202002120"⟩,
    ⟨1, [], digits "1220212212121220"⟩,
    ⟨0, [], digits "2002122000202020212200"⟩,
    ⟨1, [], digits "2002020122212122000202"⟩,
    ⟨2, digits "221201212201220212012220122012222", digits "2001220122012200212020"⟩,
    ⟨1, [], digits "20012120202012222012"⟩,
    ⟨2, digits "2212012122012212121221200212212", digits "2002020021221212120"⟩,
    ⟨1, [], digits "20020200121202001212"⟩,
    ⟨1, [], digits "2021212122002122120"⟩,
    ⟨1, [], digits "1220212212001212"⟩,
    ⟨0, [], digits "2002122000202020212200"⟩,
    ⟨1, [], digits "2002020122212122000202"⟩,
    ⟨1, [], digits "202121212"⟩]
  | true,false,.done => [
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨2, digits "2212012122012212002020202020201222", digits "2002020012120001220122"⟩,
    ⟨1, [], digits "2002020012202020200121"⟩,
    ⟨1, [], digits "202121212121212121200"⟩,
    ⟨1, [], digits "122021221212122012"⟩,
    ⟨0, [], digits "2002122000202020212200"⟩,
    ⟨1, [], digits "2002020122212122000202"⟩,
    ⟨1, [], digits "2021212122012200002"⟩,
    ⟨2, digits "2212012122012222202120122020212", digits "200212121222021212"⟩,
    ⟨1, [], digits "20021220012201220202"⟩,
    ⟨1, [], digits "200202002122002122"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "2002122000202012200212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,false,.bad => [
    ⟨1, [], digits "20020201222"⟩,
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨1, digits "22120121212020202120", digits "2002122000212212002122"⟩,
    ⟨1, [], digits "2002122000212212012120"⟩,
    ⟨1, [], digits "20020201220021221212"⟩,
    ⟨1, [], digits "202121220002122202"⟩,
    ⟨1, [], digits "1220012200012200"⟩,
    ⟨0, [], digits "2002122000202020212012"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨2, digits "2212012122012202120122201220122", digits "20012201220122002120"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨1, [], digits "200212200212212000202"⟩,
    ⟨1, [], digits "20020200020202012212"⟩,
    ⟨1, [], digits "20212122012201222220"⟩,
    ⟨1, [], digits "1220002020202020202"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,false,.live => [
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨2, digits "2212012122012202120122201220122", digits "20012201220122002120"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨1, [], digits "200212200212212000202"⟩,
    ⟨1, [], digits "20020200020202012212"⟩,
    ⟨1, [], digits "20212122012201222220"⟩,
    ⟨1, [], digits "1220002020202020202"⟩,
    ⟨0, [], digits "2002122000202012221212"⟩,
    ⟨2, digits "2212012122012212002020202021200212", digits "2002020012120001220122"⟩,
    ⟨1, [], digits "2002020012202020200121"⟩,
    ⟨1, [], digits "202121212121212121200"⟩,
    ⟨1, [], digits "122021221212122012"⟩,
    ⟨0, [], digits "2002122000202020212200"⟩,
    ⟨1, [], digits "2002020122212122000202"⟩,
    ⟨1, [], digits "202121212"⟩]
  | true,true,.done => [
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨2, digits "200212201220200212200020201222121212", digits "2002020122212122201220"⟩,
    ⟨1, [], digits "2002020001220200202020"⟩,
    ⟨1, [], digits "2021212121202002120"⟩,
    ⟨1, [], digits "1220212212121220"⟩,
    ⟨0, [], digits "2002122000202020212200"⟩,
    ⟨1, [], digits "2002020122212122000202"⟩,
    ⟨1, [], digits "2021212122012200002"⟩,
    ⟨2, digits "2212012122012222202120122020212", digits "200212121222021212"⟩,
    ⟨1, [], digits "20021220012201220202"⟩,
    ⟨1, [], digits "200202002122002122"⟩,
    ⟨1, [], digits "202121222021212"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "2002122000202012200212"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | true,true,.bad => [
    ⟨1, [], digits "20020201222"⟩,
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨1, digits "20021220122012221212222", digits "20021220002020201220"⟩,
    ⟨1, [], digits "200212200020201222120"⟩,
    ⟨1, [], digits "200202012221212220"⟩,
    ⟨1, [], digits "202121212201212"⟩,
    ⟨1, [], digits "122021221200"⟩,
    ⟨0, [], digits "200212200020202021220"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨2, digits "2212012122012202120122201220122", digits "20012201220122002120"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨1, [], digits "200212200212212000202"⟩,
    ⟨1, [], digits "20020200020202012212"⟩,
    ⟨1, [], digits "20212122012201222220"⟩,
    ⟨1, [], digits "1220002020202020202"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true,.live => [
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨2, digits "2002122012202002020001220200202020", digits "2021212121202002120"⟩,
    ⟨1, [], digits "20021222120122020212"⟩,
    ⟨1, [], digits "2002020202122001220"⟩,
    ⟨1, [], digits "202122012121212122"⟩,
    ⟨1, [], digits "1222220212012212"⟩,
    ⟨0, [], digits "2002122000202012222202"⟩,
    ⟨1, [], digits "20020201222121222012"⟩,
    ⟨2, digits "22120121220122021201222012201212", digits "2001220122012200212020"⟩,
    ⟨1, [], digits "2002122012212002020202"⟩,
    ⟨1, [], digits "200212200212212000202"⟩,
    ⟨1, [], digits "20020200020202012212"⟩,
    ⟨1, [], digits "20212122012201222220"⟩,
    ⟨1, [], digits "1220002020202020202"⟩,
    ⟨0, [], digits "200212200020"⟩]

private def endTerm : Flag → List Hop
  | .done => [
    ⟨2, digits "2212012122012202120122", digits "2001220122012"⟩,
    ⟨1, [], digits "200121202020"⟩,
    ⟨1, [], digits "2020202020"⟩,
    ⟨1, [], digits "122212122"⟩,
    ⟨0, [], digits "20021220002020201220"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | .bad => [
    ⟨2, digits "2212012122012212002020202", digits "2002020012120"⟩,
    ⟨1, [], digits "20212121220"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨1, [], digits "202121212"⟩]
  | .live => [
    ⟨2, digits "221201212201222220212", digits "2002121212"⟩,
    ⟨1, [], digits "200202020"⟩,
    ⟨1, [], digits "2021220"⟩,
    ⟨1, [], digits "12222"⟩,
    ⟨0, [], digits "20021220002020"⟩,
    ⟨1, [], digits "20020201222"⟩]

private def restart : Bool → List Hop
  | false => [
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨1, [], digits "20020201222121220002"⟩,
    ⟨2, digits "2212012122012202120122201220122", digits "20012201220122002120"⟩,
    ⟨1, [], digits "20012120202012222012"⟩,
    ⟨1, [], digits "202020202021212120"⟩,
    ⟨2, digits "221201212201222121222212002122", digits "200121212002122120"⟩,
    ⟨2, digits "2212012122012212122021212222", digits "200202001220202020"⟩,
    ⟨1, [], digits "202121212"⟩]
  | true => [
    ⟨1, [], digits "202121212"⟩,
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨2, digits "2212012122012212002020202020201222", digits "2002020012120001220122"⟩,
    ⟨1, [], digits "202121212200020202"⟩,
    ⟨1, [], digits "1220212212002122"⟩,
    ⟨1, digits "22120121212020202120122120", digits "2002122000212212002122"⟩,
    ⟨2, digits "2212012122012212002021212220212122", digits "2002020012202020202021"⟩,
    ⟨1, [], digits "202121212"⟩]

private def headPath : List Hop := [
    ⟨1, [], digits "202121212"⟩]
private def lastPath : List Hop := [
    ⟨1, [], digits "12202122"⟩,
    ⟨0, [], digits "2002122000202020212"⟩,
    ⟨1, [], digits "20020201222"⟩]

def Valid (neg value : Bool) (p : Flag) : Prop :=
  valid (mark (step (value ^^ neg) p)) (mark p) (gate neg value) (path neg value p)=true ∧
  weight (path neg value p)=16

private theorem cert0 (p : Flag) : Valid false false p := by
  unfold Valid
  cases p <;> decide +kernel

private theorem cert1 (p : Flag) : Valid false true p := by
  unfold Valid
  cases p <;> decide +kernel

private theorem cert2 (p : Flag) : Valid true false p := by
  unfold Valid
  cases p <;> decide +kernel

private theorem cert3 (p : Flag) : Valid true true p := by
  unfold Valid
  cases p <;> decide +kernel

theorem check (neg value : Bool) (p : Flag) :
    Panel (mark p) (mark (step (value ^^ neg) p)) (assemble (gate neg value)) 290 16 := by
  have e : Valid neg value p := by
    cases neg <;> cases value
    · exact cert0 p
    · exact cert1 p
    · exact cert2 p
    · exact cert3 p
  obtain ⟨a,b⟩ := e
  rw [←b,←sizeGate neg value]
  exact verify a

theorem endGate (p : Flag) :
    Panel (mark p) (mark (finish p)) (assemble stop) 104 6 := by
  have e : valid (mark (finish p)) (mark p) stop (endTerm p)=true ∧
      weight (endTerm p)=6 := by cases p <;> decide +kernel
  rw [←e.2,←sizeStop]
  exact verify e.1

theorem resetGate (hit : Bool) :
    Panel (mark (ready hit)) (mark .live) (assemble reset) 186 (10+(!hit).toNat) := by
  have e : valid (mark .live) (mark (ready hit)) reset (restart hit)=true ∧
      weight (restart hit)=10+(!hit).toNat := by cases hit <;> decide +kernel
  rw [←e.2,←sizeReset]
  exact verify e.1

theorem launch : Panel (tag true) (mark .live) (assemble enter) 14 1 :=
  verify (gs:=headPath) (ts:=enter) (by decide +kernel)

theorem recover : Panel (mark .live) (tag true) (assemble leave) 42 2 :=
  verify (gs:=lastPath) (ts:=leave) (by decide +kernel)

end Deep

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
