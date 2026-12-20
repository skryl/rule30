import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnContact

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The preassigned or generated contact becomes a standard register marker. The transfer takes exactly 99 ticks and 155 rays and returns the entire supplied continuation.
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

private theorem p0 : Works (digits "2120121") (digits "20012202") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p1 : Works (digits "20012202") (digits "20020") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p2 : Works (digits "20020") (digits "20020200") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p3 : Works (digits "20020200") (digits "202121") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p4 : Works (digits "202121") (digits "1220") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p5 : Works (digits "1220") (digits "200212200020") [false] 0 := by
  apply Field.single
  decide +kernel

private theorem p6 : Works (digits "200212200020") (digits "20020201222") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p7 : Works (digits "21201222") (digits "20012202") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p8 : Works (digits "212002") (digits "2001220122") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p9 : Works (digits "2001220122") (digits "20012120") [false] 1 := by
  apply Field.single
  decide +kernel

private theorem p10 : Works (digits "20012120") (digits "20021221200") [true] 1 := by
  apply Field.single
  decide +kernel

private theorem p11 : Works (digits "20021221200") (digits "20020200") [false] 1 := by
  apply Field.single
  decide +kernel

theorem release (a b c z : Bool) : Works (message a b c z) (register z) finish 6 := by
  intro x s n
  cases z
  · rw [message,if_neg (by decide : ¬false=true)]
    split
    · exact p7.follow (p1.follow (p2.follow (p3.follow (p4.follow (p5.follow p6)))))
    · exact p0.follow (p1.follow (p2.follow (p3.follow (p4.follow (p5.follow p6)))))
  · exact p8.follow (p9.follow (p10.follow (p11.follow (p3.follow (p4.follow p5)))))

private theorem segment {r : Nat} {u v : Trace} (h : Window x n 45 r.testBit)
    (hn : 2≤n) (l : k+15≤45)
    (f : Future x (n+k) u) (e : 4≤u.length)
    (p : examine 13 (r/2^k%2^15) [] u v=true) : Future x (n+k+15) v := by
  have t : Window x (n+k) 15 (Nat.testBit (r/2^k%2^15)) := by
    intro j hj
    rw [Nat.add_assoc,h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
      Nat.testBit_div_two_pow,Nat.add_comm k j]
  rw [past_irrelevant e _ _ _ (trace x (n+k) 4)] at p
  exact examine_ok (n:=n+k) (l:=13) (by omega) t rfl f p

theorem Contact.path (hn : 2≤n) (g : Contact x n a b c z s) :
    Future x (n+45) (prior.reverse++message a b c z) := by
  have q := segment (k:=0) g.cells hn (by decide) g.future
    (by cases a <;> cases b <;> decide) (by rw [Nat.pow_zero,Nat.div_one];exact check1 a b c z)
    (v:=first a b c z)
  have t := segment (k:=15) g.cells hn (by decide) q
    (by cases a <;> cases b <;> cases c <;> cases z <;> decide) (check2 a b c z)
  exact segment (k:=30) g.cells hn (by decide) t
    (by cases a <;> cases b <;> cases c <;> cases z <;> decide) (check3 a b c z)

theorem Contact.receive (hn : 2≤n) (g : Contact x n a b c z s) :
    Running (steps x 99) (n+155) 0 z ∧ drop (steps x 99) (n+155)=s := by
  obtain ⟨u,f⟩ := Live.split (g.path hn)
  have d : drop (steps x 27) (n+45)=inlet s := by
    rw [Repeat.before,show trace (steps x 27) (n+45) 27=prior from u,g.tail,Repeat.packed]
  obtain ⟨v,y⟩ := packet (release a b c z) (by omega) ⟨f⟩ d
  rw [show 99=27+72 by decide,steps_add]
  refine ⟨⟨rfl,y⟩,?_⟩
  change drop (steps (steps x 27) 72) (n+45+width finish)=s
  rw [Repeat.before,show trace (steps (steps x 27) 72) (n+45+width finish) 72=stack 6 from v,endStock (w:=finish) (s:=reserve 6 s) d,reserve,Repeat.packed]

theorem complete (hn : 2≤n) (m : Mark x n (register a)) (d : drop x n=stock b c s) :
    steps x 8 (n+3)=active a b c ∧ Running (steps x 107) (n+158) 0 (active a b c) ∧
      drop (steps x 107) (n+158)=s := by
  have g := arrive hn m d
  rw [show 107=8+99 by decide,steps_add x 8 99]
  exact ⟨g.pin,g.receive (by omega)⟩

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
