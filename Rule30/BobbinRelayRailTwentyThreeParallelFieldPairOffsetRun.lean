import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairOffset

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The count-controlled transition has two direct one-cell outputs. At tick 2 one cell is high exactly on high and armed. At tick 15 the meter reports the command itself. All eight cases return on one shared continuation.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Offset
open Link

variable {x s : Tape} {n : Nat} {b : Bool} {i : Fin 4}

private theorem p69 : Works (digits "21212121") (digits "20212121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p70 : Works (digits "212220200") (digits "212221") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p71 : Works (digits "212221") (digits "20012121") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p72 : Works (digits "20012121") (digits "2020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p73 : Works (digits "2020202") (digits "1222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p74 : Works (digits "21202") (digits "20021220122121") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem p75 : Works (digits "20021220122121") (digits "202021") [true] 2 := by
  apply Field.single
  decide +kernel

private theorem p76 : Works (digits "202021") (digits "1220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p77 : Works (digits "21220001") (digits "1221") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p78 : Works (digits "1221") (digits "1222") [true] 1 := by
  apply Field.single
  decide +kernel

def target : Bool → Mode → Bits
  | true,_ => (false,true)
  | false,0 => (false,false)
  | false,1 => (true,false)
  | false,2 => (true,true)
  | false,_ => (false,true)

def bridge := parse "010000"

private theorem reset (i : Mode) : mark true i=digits "21212121" := by
  decide +revert +kernel

theorem collect (b : Bool) (i : Mode) : Works (mark b i) (label (target b i)) bridge 5 := by
  intro x s n
  cases b
  case true =>
    rw [reset]
    exact p69.follow (Link.e62.follow (Link.e34.follow
      (Link.e19.follow (Link.e39.follow Link.e6))))
  case false =>
    have h := (show ∀j : Mode,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) i
    rcases h with rfl|rfl|rfl|rfl
    · exact p70.follow (p71.follow (p72.follow
      (p73.follow (Link.e6.follow Link.e26))))
    · exact p74.follow (p75.follow (p76.follow
      (Link.e2.follow (Link.e26.follow Link.e17))))
    · exact p77.follow (p78.follow (Link.e6.follow
      (Link.e26.follow (Link.e16.follow Link.e37))))
    · exact p69.follow (Link.e62.follow (Link.e34.follow
      (Link.e19.follow (Link.e39.follow Link.e6))))

def load (s : Tape) := head (prefixTape bridge (reserve 5 s))

theorem drive (hn : 2≤n) (h : State x n b i) (d : drop x n=load s) :
    Mark (steps x 114) (n+156) (label (target b i)) ∧ drop (steps x 114) (n+156)=s := by
  obtain ⟨m,e⟩ := classify (s:=prefixTape bridge (reserve 5 s)) hn h d
  obtain ⟨q,f⟩ := packet (collect b i) (by omega) m e
  rw [show 114=54+60 by rfl,steps_add]
  refine ⟨f,?_⟩
  have y : drop (steps x 54) (n+156)=reserve 5 s := endStock e
  have v : trace (steps (steps x 54) 60) (n+156) 60=stack 5 := q
  rw [Repeat.before,v,y,reserve,Repeat.packed]

def early (b : Bool) (i : Mode) := ((front b i).take 2).reverse

theorem observe (hn : 2≤n) (h : State x n b i) (d : drop x n=load s) :
    steps x 2 (n+1)=(b && decide (i=0)) ∧ steps x 15 (n+10)=b := by
  rw [load,head] at d
  obtain ⟨w,_⟩ := Stage.unpack d
  have u := (Live.split (x:=x) (n:=n) (u:=early b i) (a:=(front b i).drop 2)
    (by unfold early;rw [List.reverse_reverse,List.take_append_drop];exact arrive h)).1
  have l : ∀b : Bool,∀i : Mode,(early b i).length=2 := by decide +kernel
  rw [At,l] at u
  have g := fillLocalMany (x:=drop x n) (y:=word.testBit) w (early b i) 1 (by decide)
  constructor
  · change drop (steps x 2) n 1=_
    rw [Repeat.before,u,g,Repeat.many_ok]
    exact (show ∀b : Bool,∀i : Mode,(Repeat.manyBits (early b i) word).testBit 1=
      (b && decide (i=0)) by decide +kernel) b i
  · have e : Meter.Open x n := by
      intro j l
      rw [w j (by omega)]
      exact (show ∀r : Fin 11,word.testBit r.val=(0x628:Nat).testBit r.val by decide +kernel)
        ⟨j,l⟩
    have t := h.zero hn e
    rw [show decide ((!b).toNat=0)=b by cases b <;> rfl] at t
    exact t

end Offset

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
