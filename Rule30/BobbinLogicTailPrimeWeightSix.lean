import Rule30.BobbinLogicTailPrimeWeightProgram

/-! Switch the register on zero, preserving any count from zero to five. -/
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


namespace Weight.Six
variable {x s : Tape} {n : Nat} {i : Fin 6}

def output (i : Fin 6) : Fin 5 := if i.val=0 then 3 else 1

def raw : Nat := 0x1919512334b75b7c45e1248a68ba8
def prelude : Trace := digits "1212122012121212122012222120012121221212122222021221200212201220200212201220"
def suffix : List Tile := [0,2,2,1,0,2]

def load (s : Tape) := Rec.concat raw.testBit 114
  (Repeat.unscan prelude.reverse (tape suffix (reserve 9 s)))

private def between : Fin 6 → Trace
  | 0 => digits "200202002122"
  | 1 => digits "20021220002"
  | 2 => digits "20020201222121"
  | 3 => digits "20020201222121"
  | 4 => digits "20020201222121"
  | 5 => digits "20021220002"

private def cuts : Fin 6 → List Cut
  | 0 => [(14,digits "22120121220122021"), (14,digits "1200121212020200121212020020"), (14,digits "12122012120021222021212222012200212012221"), (14,digits "212002020020202021220202020201220121212202021201220"), (14,digits "12002021221212121200202001220122012121212122021220021202020202"), (14,digits "012222012201220200121212002122220122221212200020212212122001220122120021221")]
  | 1 => [(14,digits "2212012122012212012122012202121"), (14,digits "120012121202020012121202021221212002020201"), (14,digits "121220121200212220212122220122002120021221212120121202"), (14,digits "21200202002020202122020202020122012121220202120020212121212201222"), (14,digits "1200202122121212120020200122012201212121212202122002120202121212020200121201"), (14,digits "01222201220122020012121200212222012222121220002021221212200122012212000122012212000121")]
  | 2 => [(14,digits "2212012122012212012122012212012122012202"), (14,digits "1200121212020200121212020212212120020212212122012202"), (14,digits "12122012120021222021212222012200212002122121212012121220212121220"), (14,digits "212002020020202021220202020201220121212202021200202121212122012202120122201220"), (14,digits "12002021221212121200202001220122012121212122021220021202021212120202001212120202001220121"), (14,digits "012222012201220200121212002122220122221212200020212212122001220122120001220122120001220122120020201")]
  | 3 => [(14,digits "2212012122012212012122012212012122012212012122012202"), (14,digits "1200121212020200121212020212212120020212212122012212020200121221"), (14,digits "121220121200212220212122220122002120021221212120121212202121222201222120001"), (14,digits "21200202002020202122020202020122012121220202120020212121212201220212012212012122012202122"), (14,digits "120020212212121212002020012201220121212121220212200212020212121202020012121202020012121202020012201220"), (14,digits "012222012201220200121212002122220122221212200020212212122001220122120001220122120001220122120001220122120020202")]
  | 4 => [(14,digits "22120121220122120121220122120121220122120121220122120121220122021"), (14,digits "120012121202020012121202021221212002021221212201221202020012121202012220212202"), (14,digits "12122012120021222021212222012200212002122121212012121220212122220122212002122012202020200"), (14,digits "212002020020202021220202020201220121212202021200202121212122012202120122120121220122120121220122212122"), (14,digits "120020212212121212002020012201220121212121220212200212020212121202020012121202020012121202020012121202020012201222"), (14,digits "012222012201220200121212002122220122221212200020212212122001220122120001220122120001220122120001220122120001220122120020201")]
  | 5 => [(14,digits "2212012122012212012122012212012122012212012122012212012122012212012122012202121"), (14,digits "1200121212020200121212020212212120020212212122012212020200121212020122202002122002122012121"), (14,digits "121220121200212220212122220122002120021221212120121212202121222201222120021220122020021220122020012120"), (14,digits "21200202002020202122020202020122012121220202120020212121212201220212012212012122012212012122012212012122012212121"), (14,digits "1200202122121212120020200122012201212121212202122002120202121212020200121212020200121212020200121212020200121212020200121201"), (14,digits "01222201220122020012121200212222012222121220002021221212200122012212000122012212000122012212000122012212000122012212000122012212000121")]

private def hops : Fin 6 → List Hop
  | 0 => [
    ⟨1,[],digits "2021212220"⟩,
    ⟨2,[(14,digits "22120121220122221201")],digits "20020201"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "200122012201"⟩,
    ⟨1,[],digits "200212201221"⟩,
    ⟨1,[],digits "2002122002"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "200202000202"⟩]
  | 1 => [
    ⟨1,[],digits "20020201"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "2001220122"⟩,
    ⟨2,[(14,digits "22120121220122120000")],digits "2002020021"⟩,
    ⟨1,[],digits "20020200121202"⟩,
    ⟨1,[],digits "202121212200"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]
  | 2 => [
    ⟨1,[],digits "202121212201"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "20020200020"⟩,
    ⟨1,[],digits "20020200012121"⟩,
    ⟨1,[],digits "202121212201"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]
  | 3 => [
    ⟨1,[],digits "202121212201"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "20020200020"⟩,
    ⟨1,[],digits "20020200012121"⟩,
    ⟨1,[],digits "202121212201"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]
  | 4 => [
    ⟨1,[],digits "202121212201"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩,
    ⟨2,[(14,digits "22120121220122120021221")],digits "20020200020"⟩,
    ⟨1,[],digits "20020200012121"⟩,
    ⟨1,[],digits "202121212201"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]
  | 5 => [
    ⟨1,[],digits "20020201"⟩,
    ⟨2,[(14,digits "22120121220122021201")],digits "2001220122"⟩,
    ⟨2,[(14,digits "22120121220122120000")],digits "2002020021"⟩,
    ⟨1,[],digits "20020200121202"⟩,
    ⟨1,[],digits "202121212200"⟩,
    ⟨2,[(14,digits "22120121220122222021201")],digits "2002121212220"⟩]

private theorem arm (i : Fin 6) :
    parts ((stack i.val).reverse++pattern 4)
      (prelude++((stack i.val).reverse++between i)) (cuts i) 114 raw=true := by
  decide +revert +kernel

private theorem complete (i : Fin 6) :
    Trio.Panel (between i) (pattern (output i)) (tape suffix) 150 9 := by
  have e : valid (pattern (output i)) (between i) suffix (hops i)=true := by
    decide +revert +kernel
  have f : charge (hops i)=9 := by
    exact (by decide +kernel : ∀i,charge (hops i)=9) i
  have g := verify e
  rw [f] at g
  exact g

private theorem finish (hn : 2≤n) (a : Distance x n i.val)
    (p : Mark (steps x (12*i.val)) n (between i))
    (t : drop x n=tape suffix (reserve 9 s)) :
    State (steps x 108) (n+150) i.val (output i) ∧ drop (steps x 108) (n+150)=s := by
  have y : drop (steps x (12*i.val)) n=
      tape suffix (fillTrace (stack i.val) (reserve 9 s)) := by
    rw [Repeat.before,show trace _ _ _=stack i.val from a,t,waiting]
  have c := complete i
  obtain ⟨v,w⟩ := c.issue hn p y
  have g : Distance x (n+150) (i.val+9) := by
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i.val),Profile.join,reverse_cancel,
      show trace _ _ _=_ from v, show trace _ _ _=_ from c.through a y,
      Nat.add_comm i.val 9,←append_train]
  have m : State x (n+150) (i.val+9) (output i) := by
    refine ⟨g,?_⟩
    rw [Nat.mul_add,steps_add]
    exact w
  rw [Nat.add_comm i.val 9] at m
  refine ⟨m.delay,?_⟩
  rw [Repeat.before,show trace _ _ _=stack 9 from m.pulses.split.1,c.after t,reserve,Repeat.packed]

private theorem useArm {u : Trace} {cs : List Cut}
    (hn : 2≤n) (h : Mark x n u) (d : drop x n=load s)
    (proof : parts u (prelude++((stack i.val).reverse++between i)) cs 114 raw=true) :
    State (steps x 184) (n+264) i.val (output i) ∧ drop (steps x 184) (n+264)=s := by
  rw [load] at d
  obtain ⟨q,t⟩ := Stage.unpack d
  have u0 := (parts_ok hn h q proof).future
  rw [←List.reverse_reverse prelude] at u0
  obtain ⟨a,p⟩ := Live.split u0
  rw [List.length_reverse,show prelude.length=76 by rfl] at p
  have y : drop (steps x 76) (n+114)=tape suffix (reserve 9 s) := by
    have e : trace (steps x 76) (n+114) 76=prelude.reverse := a
    rw [Repeat.before,e,t,Repeat.packed]
  obtain ⟨r,g⟩ := Live.split p
  rw [At,stack,train_size] at r
  rw [stack,train_size] at g
  have e := finish (i:=i) (by omega) r ⟨g⟩ y
  rw [←steps_add] at e
  exact e

theorem step (hn : 2≤n) (h : State x n i.val 4) (d : drop x n=load s) :
    State (steps x 184) (n+264) i.val (output i) ∧ drop (steps x 184) (n+264)=s := by
  have u : Mark x n ((stack i.val).reverse++pattern 4) := by
    refine ⟨h.pulses.future.join ?_⟩
    rw [List.length_reverse,stack,train_size]
    exact h.marker.future
  exact useArm hn u d (arm i)

private def lateCuts : List Cut :=
  [(14,digits "22120121220122120121220122120121220122120121220122120121220122120121220122120121220"), (14,digits "120012121202020012121202021221212002021221212201221202020012121202012220200212200212200212202"), (14,digits "1212201212002122202121222201220021200212212121201212122021212222012221200212201220200212201220200212200"), (14,digits "21200202002020202122020202020122012121220202120020212121212201220212012212012122012212012122012212012122012212002"), (14,digits "1200202122121212120020200122012201212121212202122002120202121212020200121212020200121212020200121212020200121212020200121201"), (14,digits "01222201220122020012121200212222012222121220002021221212200122012212000122012212000122012212000122012212000122012212000122012212000121")]

private theorem release :
    parts ((stack 6).reverse++[hot]) (prelude++((stack 5).reverse++between 5))
      lateCuts 114 raw=true := by
  decide +kernel

private theorem first {k : Nat} (h : State x n k 4) : Future x n [hot] := by
  cases k with
  | zero =>
    have g := h.marker.future
    change Future x n ([hot]++(pattern 4).tail) at g
    rw [←List.reverse_reverse [hot]] at g
    exact (Live.split g).1
  | succ k =>
    rw [Nat.add_comm k] at h
    have g := h.pulses.split.1.future
    change Future x n ([hot]++(stack 1).reverse.tail) at g
    rw [←List.reverse_reverse [hot]] at g
    exact (Live.split g).1

theorem saturated {k : Nat} (hn : 2≤n) (h : State x n (6+k) 4) (d : drop x n=load s) :
    State (steps x 184) (n+264) 5 1 ∧ drop (steps x 184) (n+264)=s := by
  have u : Mark x n ((stack 6).reverse++[hot]) := by
    refine ⟨h.pulses.split.1.future.join ?_⟩
    rw [List.length_reverse,stack,train_size]
    exact first h.delay
  exact useArm (i:=5) hn u d release

end Weight.Six
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
