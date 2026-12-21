import Rule30.ComplexityShieldFrame
import Rule30.BobbinLogicTailPrimeWeightTrigger

/-!
The three twenty-ray plates preserve both register states in a slightly
different representation. A single 56-ray exit returns the original
register after any number of groups.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Shield.Fast
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Pair Pair.Prime
open Pair.Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {u v : Trace} {b d : Bool}

def entry (b d : Bool) := if d && !b then digits "2002020001220" else register b

private def put0 : List Hop := [
  ⟨1,[],digits "2002020001220"⟩]

private def end0 : List Hop := [
  ⟨1,[],digits "202121212"⟩,
  ⟨1,[],digits "12202122"⟩,
  ⟨0,[],digits "2002122000202020212"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def loop : List Hop := [
  ⟨1,[],digits "2002020001220"⟩]

private def exit : List Hop := [
  ⟨1,[],digits "20212121212"⟩,
  ⟨1,[],digits "1220212212"⟩,
  ⟨0,[],digits "200212200020202021220"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def put1 : List Hop := [
  ⟨1,[],digits "200212200020"⟩]

private def end1 : List Hop := [
  ⟨1,[],digits "20020201222"⟩,
  ⟨1,[],digits "202121212"⟩,
  ⟨1,[],digits "12202122"⟩,
  ⟨0,[],digits "200212200020"⟩]

theorem first (b d : Bool) :
    Trio.Panel (entry b d) (entry b true) (place 1) 20 1 := by
  cases b <;> cases d
  · exact verify (ts:=[1]) (gs:=put0) (by decide +kernel)
  · exact verify (ts:=[1]) (gs:=loop) (by decide +kernel)
  · exact verify (ts:=[1]) (gs:=put1) (by decide +kernel)
  exact verify (ts:=[1]) (gs:=put1) (by decide +kernel)

theorem final (b d : Bool) :
    Trio.Panel (entry b d) (register b) (Machine.Fixed.preload 1) 56 3 := by
  cases b <;> cases d
  · exact verify (ts:=[0,0,0,0]) (gs:=end0) (by decide +kernel)
  · exact verify (ts:=[0,0,0,0]) (gs:=exit) (by decide +kernel)
  · exact verify (ts:=[0,0,0,0]) (gs:=end1) (by decide +kernel)
  exact verify (ts:=[0,0,0,0]) (gs:=end1) (by decide +kernel)

def road : Nat → Tape → Tape
  | 0 => Machine.Fixed.preload 1
  | k+1 => fun s => place 1 (place 1 (place 1 (road k s)))

theorem transfer (k : Nat) (b d : Bool) :
    Trio.Panel (entry b d) (register b) (road k) (60*k+56) (3*k+3) := by
  induction k generalizing d with
  | zero => exact final b d
  | succ k ih =>
    rw [show 60*(k+1)+56=20+(20+(20+(60*k+56))) by omega,
      show 3*(k+1)+3=1+(1+(1+(3*k+3))) by omega]
    exact (first b d).follow ((first b true).follow ((first b true).follow (ih true)))

theorem width (k : Nat) : Prefix (road k) (60*k+56) := by
  have p : Prefix (place 1) 20 := Trio.Logic.fixed _ _
  induction k with
  | zero => exact Shield.preloadSize 1
  | succ k ih =>
    rw [show 60*(k+1)+56=20+(20+(20+(60*k+56))) by omega]
    exact p.thenDo (p.thenDo (p.thenDo ih))

def barrier (k : Nat) (s : Tape) := road k (reserve (3*k+3) s)

theorem repair (k : Nat) (hn : 2≤n) (h : Running x n i b) (a : drop x n=barrier k s) :
    Running (steps x (12*(3*k+3))) (n+(60*k+56)) i b ∧
      drop (steps x (12*(3*k+3))) (n+(60*k+56))=s := by
  obtain ⟨p,q,r⟩ := Weight.Six.carry (transfer k b false) hn h.pulses h.mark a
  exact ⟨⟨p,q⟩,r⟩

end Field.Shield.Fast
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
