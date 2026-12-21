import Rule30.BobbinLogicTailPrimeCheck
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairMeterLive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Passive bridges between the two-bit and five-label control alphabets.
Every incoming pulse is retained. The return map deliberately merges two
of the five states.
-/

namespace Field.Pair.Hybrid
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Prime

variable {x y s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace} {p q : Bits}

def front : List Tile := [0,0,0,1,2,2,2,1,1,2]
def rear : List Tile := [2,1,1,0,0,0,0,0,0]

def enter : Bits → Fin 5
  | (true,true) => 1
  | (false,true) => 4
  | (false,false) => 0
  | (true,false) => 3

def extra (p : Bits) := if p.2 then 14 else 13

def leave : Fin 5 → Bits
  | 0 => (true,true)
  | 1 => (true,true)
  | 2 => (false,false)
  | 3 => (false,true)
  | 4 => (true,false)

def release (j : Fin 5) := if j=2 then 8 else 9

private def inbound0 : List Hop := [
    ⟨0,[],digits "200212200020202021"⟩,
    ⟨1,[],digits "2002020122212122000"⟩,
    ⟨1,[],digits "202121212201220"⟩,
    ⟨1,[],digits "2002122212012202"⟩,
    ⟨2,[(14,digits "22120121220122120121221202")],digits "2002122001212220"⟩,
    ⟨2,[(14,digits "2212012122012212002122121220")],digits "200202000202020122"⟩,
    ⟨2,[(14,digits "221201212201220212012120020202")],digits "20012201220121212121"⟩,
    ⟨1,[],digits "2002122012212002121221"⟩,
    ⟨2,[],digits "20212121201"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]

private def inbound1 : List Hop := [
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨1,[(14,digits "2212012121202")],digits "20021220002122"⟩,
    ⟨2,[(14,digits "22120121220122120020212122")],digits "20020200122020202"⟩,
    ⟨2,[(14,digits "22120121220122021212212002121")],digits "20012201220122002"⟩,
    ⟨1,[],digits "20021220122120020"⟩,
    ⟨2,[],digits "202121220"⟩,
    ⟨2,[(14,digits "22120121220122221200")],digits "20020200212"⟩]

private def inbound2 : List Hop := [
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "200212200020"⟩,
    ⟨2,[(14,digits "22120121220122120020202")],digits "20020200121"⟩,
    ⟨2,[(14,digits "2212012122012202121222")],digits "200122012201"⟩,
    ⟨2,[(14,digits "2212012122012212000012121")],digits "20020200212200"⟩,
    ⟨1,[],digits "20020200121202001"⟩,
    ⟨1,[],digits "200202001220202021221"⟩,
    ⟨2,[(14,digits "22120121220122021212212002121212121")],digits "20012201220122002121201212"⟩]

private def inbound3 : List Hop := [
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "200202000"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "2001220122"⟩,
    ⟨2,[(14,digits "22120121220122120000")],digits "2002020021"⟩,
    ⟨2,[(14,digits "22120121220122021212121")],digits "20012202021"⟩,
    ⟨1,[],digits "20021220012201"⟩,
    ⟨1,[],digits "20021220012201"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "200202000202"⟩]

theorem arrive (p : Bits) :
    Trio.Panel (label p) (pattern (enter p)) (Prime.tape front) 238 (extra p) := by
  match p with
  | (true,true) =>
    have e : valid (pattern 1) (label (true,true)) front inbound0=true := by decide +kernel
    exact verify e
  | (false,true) =>
    have e : valid (pattern 4) (label (false,true)) front inbound1=true := by decide +kernel
    exact verify e
  | (false,false) =>
    have e : valid (pattern 0) (label (false,false)) front inbound2=true := by decide +kernel
    exact verify e
  | (true,false) =>
    have e : valid (pattern 3) (label (true,false)) front inbound3=true := by decide +kernel
    exact verify e

private def outbound0 : List Hop := [
    ⟨2,[(14,digits "221201212201221200")],digits "20020"⟩,
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "12202122"⟩]

private def outbound1 : List Hop := [
    ⟨2,[(14,digits "221201212201221200")],digits "20020"⟩,
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "12202122"⟩]

private def outbound2 : List Hop := [
    ⟨2,[(14,digits "22120121220121")],digits "1222"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private def outbound3 : List Hop := [
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "2002122012212002"⟩,
    ⟨2,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩]

private def outbound4 : List Hop := [
    ⟨2,[(14,digits "221201212201220212121")],digits "20012202"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩,
    ⟨1,[],digits "202121212"⟩]

theorem depart (i : Fin 5) :
    Trio.Panel (pattern i) (label (leave i)) (Prime.tape rear) 158 (release i) := by
  match i with
  | 0 =>
    have e : valid (label (true,true)) (pattern 0) rear outbound0=true := by decide +kernel
    exact verify e
  | 1 =>
    have e : valid (label (true,true)) (pattern 1) rear outbound1=true := by decide +kernel
    exact verify e
  | 2 =>
    have e : valid (label (false,false)) (pattern 2) rear outbound2=true := by decide +kernel
    exact verify e
  | 3 =>
    have e : valid (label (false,true)) (pattern 3) rear outbound3=true := by decide +kernel
    exact verify e
  | 4 =>
    have e : valid (label (true,false)) (pattern 4) rear outbound4=true := by decide +kernel
    exact verify e

end Field.Pair.Hybrid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
