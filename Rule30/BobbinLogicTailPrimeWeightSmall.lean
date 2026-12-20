import Rule30.BobbinLogicTailPrimeWeightProgram

/-! Zero-controlled transposition preserving the count on the closed range zero through two. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048


namespace Weight.Small
variable {x s : Tape} {n : Nat} {i : Fin 3} {b : Bool}

/-- Incoming and outgoing codes for the two states used by the switch. -/
def key (b : Bool) : Fin 5 := if b then 1 else 3
def flip (i : Fin 3) (b : Bool) : Bool := b ^^ decide (i.val=0)
def raw : Nat := 0xf8ba0585c613da4980ac4deea44
def tailWord : List Tile := [0,4,0,0,2,1,0,2]
def load (s : Tape) := Rec.concat raw.testBit 108 (tape tailWord (reserve 18 s))

private def between : Fin 3 → Bool → Trace
  | 0, false => digits "20021221"
  | 1, false => digits "200202001"
  | 2, false => digits "2002020001"
  | 0, true => digits "200212201221"
  | 1, true => digits "200212200"
  | 2, true => digits "200212200"

private def cuts : Fin 3 → Bool → List Cut
  | 0, false => [(14,digits "2012201220121202"), (14,digits "212121202001220122012200020"), (14,digits "22012201220122020012121202020012120121"), (14,digits "021201222012201220200212201220200212201220200121"), (14,digits "121222012201212020021201212020021201212020021201212020021221"), (14,digits "21212220202121212220202121212220202121212220202121212220202121212220201")]
  | 1, false => [(14,digits "2012201220121212121212020002021201"), (14,digits "212121202001220122012201212201221200212012221"), (14,digits "22012201220122020012121202020012121202020012120122012201"), (14,digits "02120122201220122020021220122020021220122020021220122020012202021201"), (14,digits "12122201220121202002120121202002120121202002120121202002120121202002120021221"), (14,digits "21212220202121212220202121212220202121212220202121212220202121212220202121212220212200")]
  | 2, false => [(14,digits "20122012201212121212120200121202021221212200122"), (14,digits "2121212020012201220122012122012212012122012212002122121221"), (14,digits "2201220122012202001212120202001212120202001212120202001212012212121"), (14,digits "02120122201220122020021220122020021220122020021220122020021220122020012202002"), (14,digits "12122201220121202002120121202002120121202002120121202002120121202002120121202002120020"), (14,digits "21212220202121212220202121212220202121212220202121212220202121212220202121212220202121212220212201")]
  | 0, true => [(14,digits "2012201220121212202"), (14,digits "2121212020012201220122012121202"), (14,digits "220122012201220200121212020200121212122121"), (14,digits "021201222012201220200212201220200212201220200202001220"), (14,digits "12122201220121202002120121202002120121202002120121202002122012201"), (14,digits "21212220202121212220202121212220202121212220202121212220202121212220202002021")]
  | 1, true => [(14,digits "201220122012121212121202001220"), (14,digits "212121202001220122012201212201221201212121"), (14,digits "220122012201220200121212020200121212020200121212122020"), (14,digits "0212012220122012202002122012202002122012202002122012202002020002"), (14,digits "121222012201212020021201212020021201212020021201212020021201212020021220121"), (14,digits "2121222020212121222020212121222020212121222020212121222020212121222020212121222020202")]
  | 2, true => [(14,digits "20122012201212121212120200121202021221201"), (14,digits "2121212020012201220122012122012212012122012212002021"), (14,digits "2201220122012202001212120202001212120202001212120202001212012202"), (14,digits "0212012220122012202002122012202002122012202002122012202002122012202001220122"), (14,digits "12122201220121202002120121202002120121202002120121202002120121202002120121202002120202"), (14,digits "2121222020212121222020212121222020212121222020212121222020212121222020212121222020212121222020202")]

private def list00 : List Hop := [
    ⟨1,[],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002020")],digits "200212200021"⟩,
    ⟨1,[],digits "20020201220"⟩,
    ⟨1,[],digits "202121220"⟩,
    ⟨2,[(14,digits "22120121220122221200")],digits "2002020021"⟩,
    ⟨1,[],digits "20020200121202"⟩,
    ⟨1,[],digits "202121212200"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]

private def list10 : List Hop := [
    ⟨1,[],digits "20212121"⟩,
    ⟨4,[(14,digits "22120121220122222021"), (14,digits "12121202020012121202020012122000"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "200212201221"⟩,
    ⟨1,[],digits "2002122002"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "200202000202"⟩]

private def list20 : List Hop := [
    ⟨1,[],digits "20212121"⟩,
    ⟨4,[(14,digits "22120121220122222021"), (14,digits "12121202020012121202020012122000"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "200212201221"⟩,
    ⟨1,[],digits "2002122002"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "200202000202"⟩]

private def list01 : List Hop := [
    ⟨1,[],digits "200212200"⟩,
    ⟨4,[(14,digits "2212012122012212002"), (14,digits "121212020200121212020200121201"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩,
    ⟨0,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "200212201221"⟩,
    ⟨1,[],digits "2002122002"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "200202000202"⟩]

private def list11 : List Hop := [
    ⟨1,[],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002020")],digits "200212200021"⟩,
    ⟨1,[],digits "20020201220"⟩,
    ⟨1,[],digits "202121220"⟩,
    ⟨2,[(14,digits "22120121220122221200")],digits "2002020021"⟩,
    ⟨1,[],digits "20020200121202"⟩,
    ⟨1,[],digits "202121212200"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]

private def list21 : List Hop := [
    ⟨1,[],digits "20020"⟩,
    ⟨3,[(14,digits "22120121220122021"), (14,digits "121212020200121212020200122"), (14,digits "0122012212000122012212000122012212002020")],digits "200212200021"⟩,
    ⟨1,[],digits "20020201220"⟩,
    ⟨1,[],digits "202121220"⟩,
    ⟨2,[(14,digits "22120121220122221200")],digits "2002020021"⟩,
    ⟨1,[],digits "20020200121202"⟩,
    ⟨1,[],digits "202121212200"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]

private def hops : Fin 3 → Bool → List Hop
  | 0, false => list00
  | 1, false => list10
  | 2, false => list20
  | 0, true => list01
  | 1, true => list11
  | 2, true => list21

private theorem head (i : Fin 3) (b : Bool) :
    parts ((stack i.val).reverse++pattern (key b))
      ((stack (i.val+6)).reverse++between i b) (cuts i b) 108 raw=true := by
  decide +revert +kernel

private theorem tail (i : Fin 3) (b : Bool) :
    Trio.Panel (between i b) (pattern (key (flip i b))) (tape tailWord) 206 12 := by
  have e : valid (pattern (key (flip i b))) (between i b) tailWord (hops i b)=true := by
    decide +revert +kernel
  have f : charge (hops i b)=12 := by
    exact (by decide +kernel : ∀i b,charge (hops i b)=12) i b
  have g := verify e
  rw [f] at g
  exact g

theorem step (hn : 2≤n) (h : State x n i.val (key b))
    (d : drop x n=load s) :
    State (steps x 216) (n+314) i.val (key (flip i b)) ∧ drop (steps x 216) (n+314)=s := by
  have u : Mark x n ((stack i.val).reverse++pattern (key b)) := by
    refine ⟨h.pulses.future.join ?_⟩
    rw [List.length_reverse,stack,train_size]
    exact h.marker.future
  rw [load] at d
  obtain ⟨q,t⟩ := Stage.unpack d
  obtain ⟨a,p⟩ := Live.split (parts_ok hn u q (head i b)).future
  rw [At,stack,train_size] at a
  rw [stack,train_size] at p
  have y : drop (steps x (12*(i.val+6))) (n+108)=
      tape tailWord (fillTrace (stack (i.val+6)) (reserve 18 s)) := by
    rw [Repeat.before,show trace _ _ _=stack (i.val+6) from a,t,waiting]
  have c := tail i b
  obtain ⟨v,w⟩ := c.issue (by omega) ⟨p⟩ y
  have g : Distance x (n+314) ((i.val+6)+12) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*(i.val+6)),Profile.join,reverse_cancel,
      show trace _ _ _=_ from v, show trace _ _ _=_ from c.through a y,
      Nat.add_comm (i.val+6) 12,←append_train]
  have m : State x (n+314) ((i.val+6)+12) (key (flip i b)) := by
    refine ⟨g,?_⟩
    rw [Nat.mul_add,steps_add]
    exact w
  rw [show i.val+6+12=18+i.val by omega] at m
  refine ⟨m.delay,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 18 from m.pulses.split.1,
    show n+314=n+108+206 by omega,c.after t,reserve,Repeat.packed]

end Weight.Small
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
