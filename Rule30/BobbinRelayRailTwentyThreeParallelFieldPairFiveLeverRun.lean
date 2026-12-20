import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLever

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every state follows the chosen permutation, including when the fifth label is created, kept or removed. Geometry and the complete remaining tape are independent of both state and choice.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

namespace Lever

variable {b : Bool}

private theorem part {k l : Nat} {u v : Trace} (w : Window x n 118 (word b).testBit)
    (hn : 2≤n) (e : k+(l+2)≤118) (p : Valid k l b u v) (f : Future x (n+k) u) :
    Future x (n+k+(l+2)) v := by
  have t : Window x (n+k) (l+2) (Nat.testBit (word b/2^k%2^(l+2))) := by
    intro j hj
    rw [Nat.add_assoc,w _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm k j]
  obtain ⟨r,a⟩ := p
  rw [past_irrelevant r _ _ _ (trace x (n+k) 4)] at a
  exact examine_ok (n:=n+k) (l:=l) (by omega) t rfl f a

def head (b : Bool) (s : Tape) := Rec.concat (word b).testBit 118 (Repeat.unscan lead s)

theorem enter (hn : 2≤n) (h : LiveState x n j) (d : drop x n=head b s) :
    Mark (steps x 76) (n+118) (mark (change b j)) ∧ drop (steps x 76) (n+118)=s := by
  obtain ⟨w,g⟩ := Stage.unpack d
  have a1 := part w hn (by decide) (test1 b j) (arrive h)
  have a2 := part w hn (by decide) (test2 b j) a1
  have a3 := part w hn (by decide) (test3 b j) a2
  have a4 := part w hn (by decide) (test4 b j) a3
  have a5 := part w hn (by decide) (test5 b j) a4
  have a6 := part w hn (by decide) (test6 b j) a5
  have a7 := part w hn (by decide) (test7 b j) a6
  obtain ⟨p,q⟩ := Live.split a7
  exact ⟨⟨q⟩,by rw [Repeat.before,show trace (steps x 76) (n+118) 76=lead from p,
    g,Repeat.packed]⟩

private theorem p69 : Works (digits "20012121") (digits "2020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p70 : Works (digits "2020202") (digits "1222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p71 : Works (digits "2020122212002020") (digits "2002122120202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p72 : Works (digits "2002122120202") (digits "20020201222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p73 : Works (digits "2002121221") (digits "20020201") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p74 : Works (digits "2012200000202002") (digits "20122012120122") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p75 : Works (digits "20122012120122") (digits "201220122000") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p76 : Works (digits "201220122000") (digits "20122020202") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p77 : Works (digits "20122020202") (digits "202121212") [false] 1 := by
  apply Field.single
  decide +kernel

def provisional : Digit → Bits
  | 0 => (false,false)
  | 1 => (true,false)
  | 2 => (true,true)
  | 3 => (false,true)
  | _ => (true,false)

def extra (j : Digit) := if j=2 ∨ j=4 then 4 else 3
def bridge := parse "0000"

theorem collect (j : Digit) :
    Works (mark j) (label (provisional j)) bridge (extra j) := by
  intro x s n
  have h := (show ∀i : Digit,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) j
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact p69.follow
      (p70.follow (Link.e6.follow Link.e26))
  · exact Link.e35.follow
      (Link.e2.follow (Link.e26.follow Link.e17))
  · exact p71.follow
      (p72.follow (Link.e16.follow Link.e37))
  · exact p73.follow
      (Link.e14.follow (Link.e35.follow Link.e2))
  · exact p74.follow
      (p75.follow (p76.follow p77))

def parts : List Meter.Part := [.u0,.u1]
def body := bridge ++ Meter.instruction parts

theorem complete (j : Digit) :
    Works (mark j) (label (tag j)) body (13+count j) := by
  have e : ∀j : Digit,extra j+Meter.pulses parts (provisional j)=13+count j ∧
      Meter.shift parts (provisional j)=tag j := by decide +kernel
  rw [←(e j).1,←(e j).2]
  intro x s n
  exact Works.follow (collect _) (Meter.certified _ _)

def load (b : Bool) (s : Tape) := head b (prefixTape body (reserve 13 s))

theorem run (hn : 2≤n) (h : LiveState x n j) (d : drop x n=load b s) :
    LiveState (steps x 232) (n+354) (change b j) ∧ drop (steps x 232) (n+354)=s := by
  rw [load] at d
  obtain ⟨m,e⟩ := enter hn h d
  obtain ⟨q,f⟩ := packet (complete (change b j)) (by omega) m e
  have y : Meter.State (steps x 76) (n+354) (13+count (change b j)) (tag (change b j)) := ⟨q,f⟩
  have t : trace (steps (steps x 76) 156) (n+354) 156=stack 13 := y.initial.split.1
  have a : drop (steps x 76) (n+354)=reserve 13 s := endStock e
  rw [show 232=76+156 from rfl,steps_add]
  exact ⟨y.delay,by rw [Repeat.before,t,a,reserve,Repeat.packed]⟩

theorem one (b : Bool) (s : Tape) (i : Nat) :
    load b s i=if i=0 then b else load false s i := by
  have m : ∀b : Bool, ∀i : Fin 118,(word b).testBit i.val=
      if i.val=0 then b else (word false).testBit i.val := by decide +kernel
  rw [load,load,head,head,Rec.concat,Rec.concat]
  by_cases e : i<118
  · rw [if_pos e,if_pos e]
    exact m b ⟨i,e⟩
  rw [if_neg e,if_neg e,if_neg (by omega : i≠0)]

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
