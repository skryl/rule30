import Rule30.BobbinLogicTailPrimeWeightBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One passive word swaps two live labels and consumes six pulse periods in
the laboratory frame. Its first fourteen rays separately add one pulse
exactly on label 3. The remainder compensates the write for the next lap.
-/

namespace Field.Pair.Prime.SixPulse
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s y : Tape} {n i j k l m r t : Nat} {b : Bool}

def label (b : Bool) : Fin 5 := if b then 3 else 2
def mid (b : Bool) := digits (if b then "2021212201220" else "2002122012212002")
def body : List Tile := [0,0,2,0,0,2,0,2,1,2]
def word : List Tile := 0::body
def block := tape word

private def head0 : List Hop := [
  ⟨0,[],digits "2002122012212002"⟩]
private def body0 : List Hop := [
  ⟨1,[],digits "200212200212212"⟩,
  ⟨1,[],digits "200202000202"⟩,
  ⟨2,[(14,digits "2212012122012202120121200")],digits "2001220122012"⟩,
  ⟨1,[],digits "200121202020"⟩,
  ⟨1,[],digits "2020202020"⟩,
  ⟨2,[(14,digits "221201212201222121222")],digits "200121212002"⟩,
  ⟨1,[],digits "20202020202"⟩,
  ⟨2,[(14,digits "2212012122012221212222")],digits "200121212002"⟩,
  ⟨1,[],digits "20021221212212"⟩,
  ⟨2,[(14,digits "22120121220122120021221212")],digits "200202000202"⟩]

private def head1 : List Hop := [
  ⟨1,[],digits "2021212201220"⟩]
private def body1 : List Hop := [
  ⟨1,[],digits "122000202020"⟩,
  ⟨0,[],digits "2002122000202012221212"⟩,
  ⟨2,[(14,digits "2212012122012212002020202021200212")],digits "2002020012120001220122"⟩,
  ⟨1,[],digits "202121212200020202"⟩,
  ⟨1,[],digits "1220212212002122"⟩,
  ⟨1,[(14,digits "22120121212020202120122120")],digits "200212200021221200212212012"⟩,
  ⟨1,[],digits "2002020122002122121212200"⟩,
  ⟨2,[(14,digits "22120121220122021201212020021200212")],digits "200122012201221212002020"⟩,
  ⟨1,[],digits "2002122012212002020202121212"⟩,
  ⟨3,[(14,digits "2212012122012212012122001212020012200212")],digits "212012"⟩]

theorem head (b : Bool) :
    Trio.Panel (pattern (label b)) (mid b) (place 0) 14 b.toNat := by
  cases b
  · exact verify (ts:=[0]) (gs:=head0) (by decide +kernel)
  · exact verify (ts:=[0]) (gs:=head1) (by decide +kernel)

theorem rest (b : Bool) :
    Trio.Panel (mid b) (pattern (label (!b))) (tape body) 226 (14-b.toNat) := by
  cases b
  · exact verify (ts:=body) (gs:=body0) (by decide +kernel)
  · exact verify (ts:=body) (gs:=body1) (by decide +kernel)

theorem full (b : Bool) :
    Trio.Panel (pattern (label b)) (pattern (label (!b))) block 240 14 := by
  have e := (head b).follow (rest b)
  rw [show b.toNat+(14-b.toNat)=14 by cases b <;> rfl] at e
  exact e

theorem write (hn : 2≤n) (h : Weight.State x n i (label b)) (d : drop x n=block s) :
    Distance x (n+14) (i+b.toNat) ∧
    Mark (steps x (12*(i+b.toNat))) (n+14) (mid b) ∧
    drop x (n+14)=tape body s := by
  have p : drop x n=place 0 (tape body s) := d
  obtain ⟨c,e⟩ := Weight.cross (head b) hn h p
  exact ⟨c,e,(head b).after p⟩

theorem raw (hn : 2≤n) (h : Weight.State x n i (label b)) (d : drop x n=block s) :
    Weight.State x (n+240) (i+14) (label (!b)) ∧ drop x (n+240)=s := by
  obtain ⟨c,e⟩ := Weight.cross (full b) hn h d
  exact ⟨⟨c,e⟩,(full b).after d⟩

def prolonged (b : Bool) := if b then digits "2120122121212121212" else pattern 3

theorem reach (b : Bool) :
    Trio.Panel (pattern (label b)) (prolonged b) block 240 14 := by
  cases b
  · exact full false
  have p : Trio.Panel (mid true) (prolonged true) (tape body) 226 13 := by
    exact verify (ts:=body) (u:=mid true) (v:=prolonged true) (gs:=body1.dropLast++
      [⟨3,[(14,digits "2212012122012212012122001212020012200212")],prolonged true⟩])
      (by decide +kernel)
  exact (head true).follow p

end Field.Pair.Prime.SixPulse

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
