import Rule30.BobbinRelayRailTwentyThreeResetRow

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Four encodings of two independent bits on one 372-cell tile.
The second pair starts the hidden segment 26 cells farther west.
All four present the same 23-tick clock to the neighboring tile.
-/

def payload (a b : Bool) : Nat :=
  if !a then tile b else
  if b then
    0xd37a61d49eaa7557ac74c2987ca94e3579dbeaaf2038fd4ded089e30513c30a7870851c3105c523e3be4476aa1563
  else
    0xd37a61d49eaa7557ac74c2987ca9946d5efcaf4ac3e9fd9d64ac8cd19cd59b9d79dc579f9bbf34581681636aa1563

def work (a b : Bool) (t : Nat) := Watch.advance 370 (clock.take t) (payload a b)

theorem transition (a b : Bool) : check 370 clock (payload a b) (payload a (!b))=true := by
  cases a <;> cases b <;> decide +kernel

theorem different (a b c d : Bool) : payload a b=payload c d → a=c ∧ b=d := by
  revert a b c d;decide +kernel

def stock (a b : Data) : Row := fun j =>
  if j<0 then
    let r := (-1-j).toNat
    (payload (a (r/372)) (b (r/372))).testBit (r%372)
  else board 0 (fun _ => false) j

def lane (i j : Nat) : Int := -372*↑i-1-↑j

def full (x : Row) (p : Int) (a b : Data) :=
  Layer x p base (fun i => payload (a i) (b i))

variable {x : Row} {p : Int} {a b : Data}

theorem load (a b : Data) : full (stock a b) 0 a b := by
  constructor
  · intro i j h
    rw [western,stock,if_neg (by omega)]
    exact (ArrayBit.load 0 (fun _ => false)).east _ _ h
  intro i j h
  rw [western,stock,if_pos (by omega)]
  dsimp only
  rw [show (-1-(0-372*(i:Int)-1-↑j)).toNat/372=i by omega,
    show (-1-(0-372*(i:Int)-1-↑j)).toNat%372=j by omega]

theorem flip (h : full x p a b) :
    full (run x 23) (p+23) a (fun i => !b i) :=
  Layer.shift h clock clocked (fun i => transition (a i) (b i))

theorem many (h : full x p a b) (n : Nat) :
    full (run x (46*n)) (p+↑(46*n:Nat)) a b := by
  induction n with
  | zero => simpa only [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero] using h
  | succ n ih =>
    have w := flip (flip ih)
    rw [←run_add,←run_add,show 46*n+23+23=46*(n+1) by omega,
       show p+↑(46*n:Nat)+23+23=p+↑(46*(n+1):Nat) by omega] at w
    simpa only [Bool.not_not] using w

theorem read (a b : Data) (n i j t : Nat) (u : j<372) (l : t≤23) :
    frame (stock a b) (46*n+t) (lane i j)=(work (a i) (b i) t).testBit j := by
  have h := many (load a b) n
  have w := Layer.shift h (clock.take t) (Watch.part clocked _)
    (fun i => Watch.part (transition (a i) (b i)) _)
  have z := w.west i j u
  rw [List.length_take,show clock.length=23 by rfl,Nat.min_eq_left l,
      ←run_add,western,show (0:Int)+↑(46*n:Nat)+↑t-372*↑i-1-↑j=lane i j+↑(46*n+t:Nat)
      by unfold lane;omega] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
