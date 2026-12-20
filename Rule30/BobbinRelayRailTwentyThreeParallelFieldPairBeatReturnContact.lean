import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturn

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The contact is the lowest bit of a prepared 45-ray word. Overwriting that one cell replaces the contact value without modifying any other receiver hypotheses.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Port
open Rule30.Grid.Revisit.Visit.Quad.Pulse

namespace Return
open Link

variable {x s : Tape} {n i j k : Nat} {a b c z : Bool}

structure Contact (x : Tape) (n : Nat) (a b c z : Bool) (s : Tape) : Prop where
  future : Future x n (edge a b)
  cells : Window x n 45 (target a b c z).testBit
  tail : drop x (n+45)=Repeat.unscan prior (inlet s)

theorem arrive (hn : 2≤n) (m : Mark x n (register a)) (d : drop x n=stock b c s) :
    Contact (steps x 8) (n+3) a b c (active a b c) s := by
  obtain ⟨w,u⟩ := Stage.unpack d
  have r : Window x n 3 (low b c).testBit := by
    intro j l
    rw [w _ (by omega)]
    change (head b c).testBit j=(head b c%2^3).testBit j
    rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  have y : Window x (n+3) 45 (Nat.testBit (head b c/8)) := by
    intro j l
    rw [Nat.add_assoc,w _ (by omega)]
    change (head b c).testBit (3+j)=(head b c/2^3).testBit j
    rw [Nat.testBit_div_two_pow,Nat.add_comm 3 j]
  have firstCheck := enter a b c
  rw [past_irrelevant (by cases a <;> decide : 4≤(register a).length) _ _ _
    (trace x n 4)] at firstCheck
  have f := examine_ok (n:=n) (l:=1) hn r rfl m.future firstCheck
  obtain ⟨v,g⟩ := Live.split f
  have l : (before a b).length=8 := by cases a <;> cases b <;> rfl
  rw [At,l] at v
  rw [l] at g
  have secondCheck := settle a b c
  rw [past_irrelevant (by rw [List.length_reverse,l];decide : 4≤(before a b).reverse.length)
    _ _ _ (trace x (n+3) 4)] at secondCheck
  have P : Future x (n+3) (before a b).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse,l]
    exact v
  have z := examine_ok (n:=n+3) (l:=43) (by omega) y rfl P secondCheck
  have t : trace (steps x 8) (n+3+45) 8=lead := by
    rw [Future,List.reverse_reverse,List.length_reverse] at z
    exact z
  refine ⟨g,?_,?_⟩
  · intro j hj
    change drop (steps x 8) (n+3) j=_
    have e := fillLocalMany (x:=drop x (n+3)) (y:=(head b c/8).testBit) y (before a b) j hj
    rw [Repeat.before,v,e,Repeat.many_ok,←transfer,Nat.testBit_mod_two_pow,
      decide_eq_true hj,Bool.true_and]
  · rw [Repeat.before,t,show n+3+45=n+48 by omega,u,Repeat.packed]

theorem Contact.pin (h : Contact x n a b c z s) : x n=z := by
  have g := h.cells 0 (by decide)
  rw [Nat.add_zero] at g
  rw [g]
  cases a <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem Contact.assign (hn : 2≤n) (h : Contact x n a b c z s) (v : Bool) :
    Contact (RingScan.replace x n v) n a b c v s := by
  have g : ∀j<n,x j=RingScan.replace x n v j := fun _ l => (if_neg (Nat.ne_of_lt l)).symm
  refine ⟨Race.Guard.agree hn h.future g,?_,?_⟩
  · have e : ∀a b c z v : Bool, ∀r : Fin 45, (if r.val=0 then v else
        (target a b c z).testBit r.val)=(target a b c v).testBit r.val := by decide +kernel
    intro j l
    simp only [RingScan.replace,show (n+j=n)=(j=0) by simp,h.cells j l]
    exact e a b c z v ⟨j,l⟩
  · rw [←h.tail]
    funext j
    rw [drop,drop]
    exact if_neg (by omega : n+45+j≠n)

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
