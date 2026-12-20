import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicPrefix

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A single unsigned bit toggles a running marker while keeping any existing credit.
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

namespace Toggle

def tiles (value : Bool) : List Tile := .a::gate false value
def load (value : Bool) := assemble (tiles value)
def setup (value : Bool) (s : Tape) := load value (reserve 9 s)

private def path : Bool → Bool → List Hop
  | false,false => [
    ⟨1, [], digits "202121212"⟩,
    ⟨2, digits "221201212201222220212", digits "2002121212"⟩,
    ⟨1, [], digits "2002122001220"⟩,
    ⟨1, [], digits "20020200212"⟩,
    ⟨1, [], digits "200202001212020"⟩,
    ⟨1, [], digits "202121212200"⟩,
    ⟨1, [], digits "1220212212"⟩,
    ⟨0, [], digits "200212200020202021220"⟩,
    ⟨1, [], digits "20020201222"⟩]
  | false,true => [
    ⟨1, [], digits "20020201222"⟩,
    ⟨2, digits "2212012122012202120122", digits "2001220122012"⟩,
    ⟨1, [], digits "2002122012212002"⟩,
    ⟨1, [], digits "200212200212212"⟩,
    ⟨1, [], digits "200212200122012212"⟩,
    ⟨1, [], digits "2002020021220122"⟩,
    ⟨1, [], digits "20212122202122"⟩,
    ⟨1, [], digits "1220021212212"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,false => [
    ⟨1, [], digits "202121212"⟩,
    ⟨2, digits "20021220122020021222120", digits "200202020"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨1, [], digits "2021212201220"⟩,
    ⟨1, [], digits "2002122121212"⟩,
    ⟨1, [], digits "200202002122"⟩,
    ⟨1, [], digits "2021212220"⟩,
    ⟨1, [], digits "12200212"⟩,
    ⟨0, [], digits "200212200020"⟩]
  | true,true => [
    ⟨1, [], digits "20020201222"⟩,
    ⟨2, digits "2002122012202002020001220", digits "20212121212"⟩,
    ⟨1, [], digits "200212221201220"⟩,
    ⟨1, [], digits "2002020202122"⟩,
    ⟨1, [], digits "200202000202"⟩,
    ⟨1, [], digits "2021212201220"⟩,
    ⟨1, [], digits "122000202020"⟩,
    ⟨0, [], digits "2002122000202012221212"⟩,
    ⟨1, [], digits "20020201222"⟩]

theorem panel (value b : Bool) :
    Panel (tag (!b)) (tag (!(b ^^ value))) (load value) 158 9 := by
  have e : valid (tag (!(b ^^ value))) (tag (!b)) (tiles value) (path value b)=true ∧
      weight (path value b)=9 := by cases value <;> cases b <;> decide +kernel
  rw [←e.2]
  exact verify e.1

variable {value : Bool}

theorem add (hn : 2≤n) (h : Running x n i b) (d : drop x n=load value s) :
    Running x (n+158) (i+9) (b ^^ value) ∧ drop x (n+158)=s := by
  have u : Running x n i (!(!b)) := by simpa
  simpa only [Bool.not_not] using transmit (panel value b) hn u d

theorem receive (hn : 2≤n) (h : Running x n i b) (d : drop x n=setup value s) :
    Running (steps x 108) (n+158) i (b ^^ value) ∧ drop (steps x 108) (n+158)=s := by
  rw [setup] at d
  obtain ⟨u,t⟩ := add hn h d
  rw [Nat.add_comm i] at u
  have q : trace (steps x 108) (n+158) 108=stack 9 := u.pulses.split.1
  exact ⟨u.delay,by rw [Repeat.before,q,t,reserve,Repeat.packed]⟩

theorem switch (p : Prefix w n) (e : 2≤n) (value alt : Bool) (s : Tape) :
    steps (w (load value s)) 8=
      RingScan.replace (steps (w (load alt s)) 8) (n+31) value :=
  Logic.switch (p.thenDo (append [.a])) (by omega) false value alt s

theorem input (p : Prefix w n) (e : 2≤n) (value : Bool) (s : Tape) :
    steps (w (setup value s)) 8 (n+31)=value := by
  have q := congrFun (switch p e value false (reserve 9 s)) (n+31)
  rw [RingScan.replace,if_pos rfl] at q
  exact q

end Toggle

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
