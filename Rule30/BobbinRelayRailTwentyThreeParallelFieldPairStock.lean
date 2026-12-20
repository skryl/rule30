import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairProgram

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The same fixed periodic exteriors work for every two-register program. Both operands remain independent sites even after the entire program and its final observation have been installed.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

open Write.Mixed (Clean)

variable {j : Nat}

theorem Gate.clean (a : Gate) (g : Clean x n k) :
    Clean (a.load x) (83+(n+20*56)) (k+56) := by
  have e := (((g.pulse 4).field bridge).scan a.prior).put a.head.testBit 13
  rw [show width bridge=70 from rfl,show a.prior.length=8 by cases a <;> rfl] at e
  rw [show 83+(n+20*56)=13+(70+(n+20*(12*4))+20*8) by omega,
    show k+56=k+12*4+8 by omega]
  exact e

theorem cleanChain (w : List Gate) (g : Clean x n k) :
    Clean (chain w x) (83*w.length+(n+20*(56*w.length))) (k+56*w.length) := by
  induction w with
  | nil => simpa [chain] using g
  | cons a w ih =>
    rw [chain,List.length_cons,
      show 83*(w.length+1)+(n+20*(56*(w.length+1)))=
        83+(83*w.length+(n+20*(56*w.length))+20*56) by omega,
      show k+56*(w.length+1)=k+56*w.length+56 by omega]
    exact a.clean ih

theorem cleanProgram (w : Program) (g : Clean x n k) :
    Clean (load w x) (747*w.length+(n+20*(504*w.length))) (k+504*w.length) := by
  induction w with
  | nil => simpa [load] using g
  | cons f w ih =>
    have e := cleanChain (Gate.read::compile f) ih
    rw [List.length_cons,length] at e
    rw [List.length_cons,load,
      show 747*(w.length+1)+(n+20*(504*(w.length+1)))=
        83*(8+1)+(747*w.length+(n+20*(504*w.length))+20*(56*(8+1))) by omega,
      show k+504*(w.length+1)=k+504*w.length+56*(8+1) by omega]
    exact e

theorem cleanSeed (p : Bits) (g : Clean x n k) :
    Clean (seed p x) (108+(n+20*62)) (k+62) := by
  have d := ((((g.pulse 5).field bootBridge).scan bootPrior).put
    (bootHead p.1).testBit 8).put (Field.head p.2).testBit 16
  rw [show width bootBridge=84 from rfl,show bootPrior.length=2 from rfl] at d
  rw [show 108+(n+20*62)=16+(8+(84+(n+20*(12*5))+20*2)) by omega,
    show k+62=k+12*5+2 by omega]
  exact d

def pad (j : Nat) := (20-(191+747*j)%20)%20
def stock (j : Nat) := Rec.concat (fun _ => false) (pad j)
  (Repeat.unscan (history.take 2) Ripple.tail)
def cut (j : Nat) := 191+747*j+pad j+20*(120+504*j)
def initial (w : Program) (p : Bits) := board w p (stock w.length)

theorem phase (j : Nat) : cut j%20=0 := by
  unfold cut pad
  omega

theorem fixed (w : Program) (p : Bits) : drop (initial w p) (cut w.length)=Ripple.tail := by
  have e : Clean Ripple.tail 0 0 := by
    rw [Clean]
    funext i
    rw [drop,Nat.zero_add]
    rfl
  have g := cleanSeed p (cleanProgram w (Gate.read.clean
    ((e.scan (history.take 2)).put (fun _ => false) (pad w.length))))
  rw [show (history.take 2).length=2 from rfl,Clean,Ripple.wheel,
    show (0+2+56+504*w.length+62)%12=0 by omega] at g
  rw [cut,
    show 191+747*w.length+pad w.length+20*(120+504*w.length)=
      108+(747*w.length+(83+(pad w.length+(0+20*2)+20*56)+20*(504*w.length))+20*62) by omega]
  exact g

theorem independent (w : Program) (p : Bits) (i : Nat) :
    initial w p i=if i=9 then p.2 else if i=18 then p.1 else initial w (false,false) i :=
  pins p _ i

theorem raw (u v : Program) (p : Bits) :
    let x := row (initial (u++v) p)
    let t := 70+504*u.length
    let j : Int := -40-243*↑u.length
    Rule30.run x t j=(result u p).1 ∧ Rule30.run x t (j-1)=(result u p).2 :=
  output u v p _

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
