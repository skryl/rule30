import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At all scales the selector and target can both be ordinary independent
input cells. Only the selector polarity is scale-dependent.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Wire

theorem away (p : Source) (k : Nat) (a : Bool) (j : Nat) (e : j≠pos p k) :
    select p k a j=select p k false j := by
  rw [select,select,splice,splice]
  have z : j<pos p k+a.toNat ↔ j<pos p k+false.toNat := by cases a <;> simp <;> omega
  simp [z]

theorem changed (p : Source) (k : Nat) :
    select p k true (pos p k)≠select p k false (pos p k) := by
  intro e
  have g : select p k true=select p k false := by
    funext j
    by_cases a : j=pos p k
    · rwa [a]
    exact away p k true j a
  have w := hit p k true
  rw [g,hit] at w
  cases w

def polarity (p : Source) (k : Nat) := select p k false (pos p k)

theorem direct (p : Source) (k : Nat) (a : Bool) :
    select p k (a ^^ polarity p k) (pos p k)=a := by
  have g := changed p k
  rw [polarity]
  generalize e : select p k false (pos p k)=w at *
  cases w <;> cases a <;> simp [e] at * <;> assumption

def load (p : Source) (k : Nat) (a b : Bool) (s : Tape) :=
  Rec.concat (select p k (a ^^ polarity p k)) (pin p (k+1)) (Rec.concat (fun _ => b) 1 s)

theorem layout (p : Source) (k : Nat) (a b : Bool) (s : Tape) (j : Nat) :
    load p k a b s j =
      if j=pos p k then a else if j=pin p (k+1) then b else load p k false false s j := by
  have u := bounds p k
  by_cases h : j=pos p k
  · rw [h,if_pos rfl,load,Rec.concat,if_pos u.2,direct]
  rw [if_neg h]
  by_cases q : j=pin p (k+1)
  · rw [q,if_pos rfl,load,Rec.concat,if_neg (by omega),Rec.concat,if_pos (by omega)]
  rw [if_neg q,load,load]
  by_cases z : j<pin p (k+1)
  · simp only [Rec.concat,if_pos z,away _ _ _ j h]
  simp [Rec.concat,z,show ¬j-pin p (k+1)<1 by omega]

theorem lower (p : Source) (k : Nat) (a b : Bool) (s : Tape) :
    ∀j<pin p k,load p k a b s j=false := by
  intro j e
  have h := inc p k
  rw [load,Rec.concat,if_pos (by omega),select,sameSmall _ _ _ _ e]

theorem transfer (p : Source) (k : Nat) (a b : Bool) (s : Tape) :
    applyAt p (2^k) (load p k a b s) (pin p (k+1))=(b ^^ (a ^^ polarity p k)) := by
  have h : ∀j<pin p (k+1),load p k a b s j=select p k (a ^^ polarity p k) j := fun _ h => if_pos h
  have g := Machine.Fixed.delta (route p (2^k)) h
  change (applyAt p (2^k) (load p k a b s) (pin p (k+1)) ^^
    applyAt p (2^k) (select p k (a ^^ polarity p k)) (pin p (k+1)))=_ at g
  have t : load p k a b s (pin p (k+1))=b := by
    rw [load,Rec.concat,if_neg (by omega),Rec.concat,if_pos (by omega)]
  have v (c : Bool) : select p k c (pin p (k+1))=false := by
    have u := bounds p k
    have j : ¬pin p (k+1)<pos p k+c.toNat := by cases c <;> simp <;> omega
    rw [select,splice,if_neg j,install,payload,Rec.concat,if_neg (by omega),Rec.concat,if_pos (by omega)]
  rw [t,v,hit] at g
  exact (by decide : ∀u v w : Bool,(u ^^ v)=(w ^^ false) → u=(w ^^ v)) _ _ _ g

end Wire

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
