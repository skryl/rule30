import Rule30.BobbinRelayRailTwentyThreeParallelFieldOffset

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
An unbounded comparison that physically supplies the next carry.
The first 16 rays separate the cases. Four 14-ray records convert
the resulting trits to the ordinary adder interface. Both polarities
have identical duration and width.
-/

namespace Field.Select
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def test (pol z : Bool) := pol==z
def key (pol : Bool) : Nat := if pol then 0xdc05 else 0x9375

def lead (pol : Bool) : Trace :=
  (digits (if pol then "202001212001" else "220012202021")).reverse

def code : Bool → Bool → Trace
  | false,false => digits "222120121212"
  | false,true => digits "22212002"
  | true,false => digits "212120021212"
  | true,true => digits "2121201212"

def finish := [false,false,false,false]
def load (pol : Bool) (s : Tape) :=
  Rec.concat (key pol).testBit 16 (Repeat.unscan (lead pol) (prefixTape finish (reserve 3 s)))

theorem certified (pol c z : Bool) :
    examine 14 (key pol) [] (firstTrace c z) ((lead pol).reverse ++ code pol z)=true := by
  cases pol <;> cases c <;> cases z <;> decide +kernel

theorem transit (pol z : Bool) :
    Works (code pol z) (register (test pol z)) finish 3 := by
  cases pol <;> cases z
  · exact Works.follow (v:=digits "21222121212") (w:=[false]) (k:=1)
      (single (by decide +kernel))
      (Works.follow (v:=digits "202121212") (w:=[false]) (k:=1)
        (single (by decide +kernel))
        (Works.follow (v:=digits "12202122") (w:=[false]) (r:=[false]) (k:=1) (l:=0)
          (single (by decide +kernel)) (single (by decide +kernel))))
  · exact Works.follow (v:=digits "212212") (w:=[false]) (k:=1)
      (single (by decide +kernel))
      (Works.follow (v:=digits "1212") (w:=[false]) (k:=1)
        (single (by decide +kernel))
        (Works.follow (v:=digits "20021220002020") (w:=[false]) (r:=[false]) (k:=0) (l:=1)
          (single (by decide +kernel)) (single (by decide +kernel))))
  · exact Works.follow (v:=digits "212212122") (w:=[false]) (k:=1)
      (single (by decide +kernel))
      (Works.follow (v:=digits "1212212") (w:=[false]) (k:=1)
        (single (by decide +kernel))
        (Works.follow (v:=digits "200212200020201222") (w:=[false]) (r:=[false]) (k:=0) (l:=1)
          (single (by decide +kernel)) (single (by decide +kernel))))
  · exact Works.follow (v:=digits "212221212") (w:=[false]) (k:=1)
      (single (by decide +kernel))
      (Works.follow (v:=digits "202121212") (w:=[false]) (k:=1)
        (single (by decide +kernel))
        (Works.follow (v:=digits "12202122") (w:=[false]) (r:=[false]) (k:=1) (l:=0)
          (single (by decide +kernel)) (single (by decide +kernel))))

variable {x s : Tape} {n i : Nat} {c pol : Bool}

theorem contact (h : Running x n i c) (d : drop x n=load pol s) :
    steps x 9 n=(!(i==0)) := by
  have g := headTrace h
  let u := ((firstTrace c (i==0)).take 9).reverse
  have r := (Live.split (x:=x) (n:=n) (u:=u) (a:=(firstTrace c (i==0)).drop 9)
    (by unfold u;rw [List.reverse_reverse,List.take_append_drop];exact g)).1
  rw [At,show u.length=9 by unfold u;cases c <;> cases (i==0) <;> rfl] at r
  obtain ⟨w,_⟩ := Stage.unpack d
  change drop (steps x 9) n 0=_
  rw [Repeat.before,r]
  have t := fillLocalMany (x:=drop x n) (y:=(key pol).testBit) w u 0 (by decide)
  rw [Repeat.many_ok] at t
  refine t.trans ?_
  unfold u
  cases pol <;> cases c <;> cases (i==0) <;> decide +kernel

theorem branch (hn : 2≤n) (h : Running x n i c) (d : drop x n=load pol s) :
    Running (steps x 48) (n+72) 0 (test pol (i==0)) ∧ drop (steps x 48) (n+72)=s := by
  obtain ⟨w,t⟩ := Stage.unpack d
  have q := certified pol c (i==0)
  have l : 4≤(firstTrace c (i==0)).length := by cases c <;> cases (i==0) <;> decide
  rw [past_irrelevant l _ _ _ (trace x n 4)] at q
  have u := examine_ok (l:=14) hn w rfl (headTrace h) q
  obtain ⟨g,y⟩ := Live.split u
  have m : (lead pol).length=12 := by cases pol <;> rfl
  rw [At,m] at g
  rw [m] at y
  have e : drop (steps x 12) (n+16)=prefixTape finish (reserve 3 s) := by
    rw [Repeat.before,g,t,Repeat.packed]
  obtain ⟨p,j⟩ := packet (transit pol (i==0)) (by omega) ⟨y⟩ e
  rw [show 48=12+36 by decide,steps_add]
  refine ⟨⟨rfl,j⟩,?_⟩
  have k : drop (steps x 12) (n+72)=reserve 3 s := endStock e
  have r : trace (steps (steps x 12) 36) (n+72) 36=stack 3 := p
  rw [Repeat.before,r,k,reserve,Repeat.packed]

end Field.Select

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
