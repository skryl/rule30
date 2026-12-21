import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFastWall
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateLookup
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelaySaturateGate

/-!
A common 180-ray adapter admits either control label. One shield after
the entire table makes the raw continuation independent of its contents.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Saturate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Weight.Range.Twelve (device)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Shield (Frame)

def clear : List Tile := [0,4,0,4,0,0]

private def clear0 : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩,
  ⟨4,[(14,digits "22120121220122120121220012120"),(14,digits "1212120202001212120202001212120202012212"),(14,digits "0122012212000122012212000122012212000122012202120200")],digits "200202001212020"⟩,
  ⟨1,[],digits "202121212200"⟩,
  ⟨4,[(14,digits "221201212201222220212012"),(14,digits "121212020200121212020200121220001220"),(14,digits "01220122120001220122120001220122120001212020202")],digits "12221200"⟩,
  ⟨0,[],digits "20021220002020202"⟩,
  ⟨1,[],digits "20020201222"⟩]

private def clear1 : List Hop := [
  ⟨1,[],digits "2021212201220"⟩,
  ⟨4,[(14,digits "2212012122012222120000"),(14,digits "121212020200121212020200121201212"),(14,digits "012201221200012201221200012201221200012120200")],digits "12222"⟩,
  ⟨0,[],digits "20021220002020"⟩,
  ⟨4,[(14,digits "221201212201221200202020202"),(14,digits "12121202020012121202020012120122012122"),(14,digits "012201221200012201221200012201221200012120002122")],digits "1222220122"⟩,
  ⟨0,[],digits "200212200020201222"⟩,
  ⟨1,[],digits "20020201222"⟩]

theorem clear_ok (b : Bool) :
    Trio.Panel (pattern (label b)) (register false) (tape clear) 180 10 := by
  cases b
  · exact verify (ts:=clear) (gs:=clear0) (by decide +kernel)
  exact verify (ts:=clear) (gs:=clear1) (by decide +kernel)

variable (f : Nat → Bool)

def depth (j : Nat) := 4*(565+(j+10))+3
def cover (j : Nat) := 180+(9992+(60*(565+(j+10))+56))
def origin (j : Nat) := depth j+20
def space (j : Nat) := cover j+336

def prep (f : Nat → Bool) (j : Nat) (s : Tape) :=
  reserve (j+10) (sensor f (Shield.Fast.barrier (565+(j+10)) (Cascade.hold (depth j) s)))
def stock (f : Nat → Bool) (j : Nat) (s : Tape) :=
  tape clear (prep f j (tape (emit (f 0)) s))

theorem shield (j : Nat) : Prefix (prep f j) (9992+(60*(565+(j+10))+56)) := by
  obtain ⟨p,q,h⟩ := Shield.Fast.install (alignment f) (j+10)
  have e : prep f j=p := by
    funext s
    rw [prep,h,reserve,Cascade.hold,depth,Repeat.unpacked]
  rw [e]
  exact q

theorem size (j : Nat) : Prefix (stock f j) (space j) := by
  have e := ((Flag.tiles clear).thenDo (shield f j)).thenDo (Flag.tiles (emit (f 0)))
  rw [emit_size] at e
  exact e

theorem cancel (j : Nat) (s : Tape) :
    Cascade.hold (j+10) (prep f j s)=sensor f (Shield.Fast.barrier (565+(j+10)) (Cascade.hold (depth j) s)) := by
  rw [Cascade.hold,prep,reserve,Repeat.packed]

theorem repair (hn : 2≤n) (h : Running x n i false) (v : drop x n=Cascade.hold (j+10) (prep f j s)) :
    Running (steps x (6780+12*(3*(565+(j+10))+3))) (n+9992+(60*(565+(j+10))+56))
      (bit f i).toNat (!(bit f i)) ∧
      drop (steps x (6780+12*(3*(565+(j+10))+3))) (n+9992+(60*(565+(j+10))+56))=Cascade.hold (depth j) s := by
  obtain ⟨g,p⟩ := test f hn h (v.trans (cancel f j s))
  rw [steps_add]
  exact Shield.Fast.repair (565+(j+10)) (by omega) g p

end Field.Pair.Prime.SixPulse.Command.Saturate
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
