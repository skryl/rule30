import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveLeverTriple

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A passive pad preserves each of the five states. Its length depends only on the number of remaining raw cells. The combined pulse action of the triple and pad is the identity on the entire finite remainder.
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

def space (m : Nat) := List.replicate (4*m) false

theorem moreSpace (m : Nat) : space (m+1)=Meter.Part.four.word++space m := by
  rw [space,show 4*(m+1)=4*m+4 by omega]
  rfl

theorem spaceWidth (m : Nat) : width (space m)=56*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [moreSpace,Field.count,ih,show width Meter.Part.four.word=56 from rfl]
    omega

theorem identity (m : Nat) (p : Bits) :
    Works (label p) (label p) (space m) (3*m) := by
  induction m with
  | zero =>
    intro x s n _ h d _
    exact ⟨⟨h,d⟩,rfl⟩
  | succ m ih =>
    rw [moreSpace,show 3*(m+1)=3+3*m by omega]
    intro x s n
    exact Works.follow (Meter.Part.correct .four p) ih

def pause (m : Nat) (s : Tape) := prefixTape (space m) (reserve (3*m) s)

theorem idle (m : Nat) (hn : 2≤n) (h : LiveState x n j) (d : drop x n=pause m s) :
    LiveState (steps x (36*m)) (n+56*m) j ∧ drop (steps x (36*m)) (n+56*m)=s := by
  rw [pause] at d
  have y := h.through (identity m _) hn d
  rw [spaceWidth,Nat.add_comm (count j)] at y
  have p : trace (steps x (12*(3*m))) (n+56*m) (12*(3*m))=stack (3*m) :=
    y.initial.split.1
  have g : drop x (n+56*m)=reserve (3*m) s := by rw [←spaceWidth];exact endStock d
  rw [show 36*m=12*(3*m) by omega]
  exact ⟨y.delay,by rw [Repeat.before,p,g,reserve,Repeat.packed]⟩

def repeatCount : Nat → Nat
  | 0 => 174
  | k+1 => 4*repeatCount k+58

theorem enough (k : Nat) : 696≤4*repeatCount k ∧ 2^k ∣ 58+3*repeatCount k := by
  induction k with
  | zero => exact ⟨by decide,Nat.one_dvd _⟩
  | succ k ih =>
    obtain ⟨l,z,h⟩ := ih
    rw [repeatCount,Nat.pow_succ]
    refine ⟨by omega,2*z,?_⟩
    rw [Nat.mul_assoc,←Nat.mul_assoc 2 2,Nat.mul_left_comm,←h]
    omega

theorem multiple (k m : Nat) (s : Tape) (a : 2^k ∣ m) :
    ∀i<k,fillTrace (stack m) s i=s i := by
  obtain ⟨t,rfl⟩ := a
  induction t with
  | zero => rw [Nat.mul_zero];exact fun _ _ => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm,stack,append_train]
    rw [fill_append]
    intro i l
    exact (Machine.Fixed.restores k _ i l).trans (ih i l)

theorem reverse (k m : Nat) (s : Tape) (a : 2^k ∣ m) :
    ∀i<k,reserve m s i=s i := by
  have r := multiple k m (reserve m s) a
  rw [reserve,Repeat.packed] at r
  exact fun i l => (r i l).symm

end Lever

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
