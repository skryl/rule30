import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftCrop

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
For every accepted field the input prefix itself is fixed under every number of inverse Q periods. No condition on the continuation is needed.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x : Tape} {n i : Nat}

theorem initialSegment (x : Tape) (n : Nat) (s : Tape) :
    ∀i<n,Rec.concat x n s i=x i := fun _ l => if_pos l

theorem changeTail (h : Returns x n) (s : Tape) : Returns (Rec.concat x n s) n := by
  intro m
  exact ⟨m,Nat.le_refl _,(Profile.cover (initialSegment x n s) _).trans (all h m)⟩

theorem raw (x : Tape) (i : Nat) (q : Cycle (ray x i) 12) (p : Cycle (ray x (i+1)) 12) :
    reserve 1 x i=x i := by
  have l : (ray x (i+1) 12).bit=((ray x (i+1) 11).bit ^^ (ray x i 12).opened) :=
    derivative (ray x i) (x i) 11
  rw [show 12=0+12 by rfl,p 0,q 0] at l
  have r : (ray x (i+1) 0).bit=(x i ^^ (ray x i 0).opened) := by
    rw [ray,move]
    cases x i <;> cases ray x i 0 <;> rfl
  rw [r] at l
  rw [lastPulse]
  exact (Bool.xor_left_inj.mp l).symm

theorem passive (p : ∀i≤n,Cycle (ray x i) 12) (k : Nat) (i : Nat) (l : i<n) :
    reserve k x i=x i := by
  have one := raw x i (p _ (by omega)) (p _ (by omega))
  cases k with
  | zero => rfl
  | succ k =>
    have r (j : Nat) : ray x (i+1) (11+12*j)=ray x (i+1) 11 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,p (i+1) l,ih]
    change drop (Repeat.unscan (stack (k+1)) x) i 0=_
    rw [Race.Guard.Stable.after,rays,show 12*(k+1)=11+12*k+1 by omega]
    have y : Repeat.unscan (crop (ray x i) 0 (11+12*k+1)) (drop x i) 0=
        (ray x (i+1) (0+(11+12*k))).bit := outlet rfl _
    rw [y,Nat.zero_add,r,←lastPulse,one]

theorem fixed (book : Book) (p : book.Valid) (h : Returns x n) (k : Nat) :
    ∀i<n, reserve k x i=x i := passive (Book.noLift p x n (boundary h)) k

theorem attach (book : Book) (p : book.Valid) (h : Returns x n) (k : Nat) (s : Tape) :
    reserve k (Rec.concat x n s)=Rec.concat x n (reserve k s) := by
  funext i
  by_cases e : i<n
  · rw [fixed book p (changeTail h s) _ _ e,initialSegment _ _ _ _ e,initialSegment _ _ _ _ e]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  change drop (Repeat.unscan (stack k) (Rec.concat x n s)) n j=
    drop (Rec.concat x n (reserve k s)) n j
  rw [Race.Guard.Stable.after,all (changeTail h s),Rec.tail,Rec.tail]
  rfl

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
