import Rule30.BobbinRelayRailTwentyThreeParallelFieldFinite

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A four-record idle pass preserves the carry and the complete
pulse distance. At most four passes align a finite program with
one fixed spatial phase of the 20-ray exterior.
-/

namespace Field.Machine
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Finite

def pad : Nat → Tape
  | 0 => Ripple.tail
  | k+1 => prefixTape Select.finish (pad k)

def extra (p : Script) := widthOf p / 4 % 5
def cut (p : Script) := 16+(widthOf p+(56*extra p+20*cost p))
def seed (p : Script) (c : Bool) :=
  Rec.concat (Field.head c).testBit 16 (emit p (pad (extra p)))

theorem aligned (p : Script) : extra p<5 ∧ cut p%20=16 := by
  have h : widthOf p%4=0 := by
    induction p with
    | nil => rfl
    | cons a p ih =>
      rw [widthOf]
      cases a <;> simp only [Op.size] <;> omega
  unfold extra cut
  unfold extra
  omega

theorem idle (c : Bool) : Works (register c) (register c) Select.finish 3 := by
  have a : Works (token 0) (token 1) [false] 0 := single (by decide +kernel)
  have b : Works (token 1) (token 2) [false] 1 := single (by decide +kernel)
  have d : Works (token 2) (token 3) [false] 1 := single (by decide +kernel)
  have e : Works (token 3) (token 0) [false] 1 := single (by decide +kernel)
  intro x s n
  cases c
  · exact d.follow (e.follow (a.follow b)) (x:=x) (s:=s) (n:=n)
  · exact b.follow (d.follow (e.follow a)) (x:=x) (s:=s) (n:=n)

theorem passive (r : Nat) : Stable (pad r) := by
  induction r with
  | zero => exact Ripple.stable
  | succ r ih => exact prepend _ ih

theorem fresh (r : Nat) : drop (pad r) (56*r)=Ripple.tail := by
  induction r with
  | zero => funext i;rw [drop,Nat.mul_zero,Nat.zero_add,pad]
  | succ r ih =>
    rw [pad,Nat.mul_succ,Nat.add_comm,Rec.split,←show width Select.finish=56 by rfl,later]
    exact ih

theorem commonStock (p : Script) (c : Bool) : drop (seed p c) (cut p)=Ripple.tail := by
  rw [seed,cut,Rec.split,Rec.tail]
  exact clear p (fresh _)

variable {x : Tape} {n i : Nat} {c : Bool}

theorem coast (r : Nat) (hn : 2≤n) (h : Running x n i c) (d : drop x n=pad r) :
    Running (steps x (36*r)) (n+56*r) i c ∧
      drop (steps x (36*r)) (n+56*r)=Ripple.tail := by
  induction r generalizing x n with
  | zero => exact ⟨h,d⟩
  | succ r ih =>
    have g := elapsed (idle c) hn h d
    rw [show width Select.finish=56 by rfl,Nat.add_comm i 3] at g
    have t : drop x (n+56)=pad r := endStock (w:=Select.finish) d
    have y := g.pulses.split.1.stock t (passive r)
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm (36*r),Nat.add_comm (56*r),steps_add,
      ←Nat.add_assoc]
    exact ih (by omega) g.delay y

def finishTime (p : Script) := cost p+36*extra p
def finishRay (p : Script) := 16+widthOf p+56*extra p

theorem finish (p : Script) (c : Bool) (l : valid p ⟨c,0⟩) :
    let r := evaluate p ⟨c,0⟩
    Running (steps (seed p c) (finishTime p)) (finishRay p) r.pulses r.data ∧
      drop (steps (seed p c) (finishTime p)) (finishRay p)=Ripple.tail := by
  have t : Window (seed p c) 0 (14+2) (Field.head c).testBit := by
    intro i hi
    rw [Nat.zero_add]
    exact if_pos hi
  have h : Running (seed p c) 16 0 c := by
    refine ⟨rfl,⟨Live.fits_ok t ?_⟩⟩
    cases c <;> decide +kernel
  obtain ⟨y,d⟩ := execute p ⟨c,0⟩ (by decide) h (Rec.tail _ _ _) l
  dsimp only
  rw [finishTime,steps_add]
  exact coast (extra p) (by omega) y d

end Finite
end Field.Machine

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
