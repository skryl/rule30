import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairBeatReturnRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Preconditioning the receiver for j visits never changes the low operand pins. Thus the same recurrent gate operates on every waiting visit, including at the sites observed before and after release.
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

private theorem same {x y : Tape} (r : Trace) (g : ∀j<4,x j=y j) :
    ∀j<4, Repeat.unscan r x j=Repeat.unscan r y j := by
  induction r generalizing x y with
  | nil => exact g
  | cons p r ih =>
    rw [Repeat.unscan,Repeat.unscan]
    apply ih
    intro j hj
    rw [send,send,sameCarry (x:=x) (y:=y) (l:=j+1) (fun u l => g u (by omega))]

private theorem priorWord {r : Trace} {w : Nat}
    (g : ∀j<4,x j=(Repeat.manyBits r w%16).testBit j) :
    ∀j<4, Repeat.unscan r x j=w.testBit j := by
  have f : ∀j<4,x j=fillTrace r w.testBit j := by
    intro j l
    rw [g _ l,Repeat.many_ok,show 16=2^4 by rfl,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and]
  have t := same r f
  rw [Repeat.unpacked] at t
  exact t

theorem lowPins (j : Nat) (b c : Bool) (s : Tape) :
    ∀r<4,rewind j (stock b c s) r=(placed b true c).testBit r := by
  induction j with
  | zero =>
    have m : ∀b c : Bool, ∀r : Fin 4, (head b c).testBit r.val=
        (placed b true c).testBit r.val := by decide +kernel
    intro r l
    rw [rewind,stock,Rec.concat,if_pos (by omega)]
    exact m b c ⟨r,l⟩
  | succ j ih =>
    have k : Repeat.manyBits (Beat.cycle .long).reverse (placed b true c)%16=placed b true c := by
      cases b <;> cases c <;> decide +kernel
    rw [rewind]
    apply priorWord
    rw [k]
    exact ih

theorem status (h : Running x n (8*i) false) (d : drop x n=load j b c s) :
    State x n i b true c := by
  have m : ∀b c : Bool, ∀r : Fin 24,
      (if r.val<20 then (Beat.word .long).testBit r.val else
        (pins b true c).testBit (r.val-20))=(code b true c).testBit r.val := by decide +kernel
  have u := priorWord (r:=Beat.lead .long) (w:=pins b true c) (lowPins j b c s)
  refine ⟨h,?_⟩
  intro r hr
  rw [←show drop x n r=x (n+r) from rfl,d,load,Beat.block,Rec.concat,
    show Beat.width .long=20 from rfl,←show _=(code b true c).testBit r from m b c ⟨r,hr⟩]
  dsimp only
  split
  · rfl
  exact u _ (by omega)

end Return

end Port

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
