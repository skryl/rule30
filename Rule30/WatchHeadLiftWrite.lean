import Rule30.WatchHeadLiftTravel

/-!
The two raw addresses immediately below the pair are still on their
regular trajectory at first contact. The next update disagrees with
the undisturbed write at exactly one of these addresses.
-/
namespace Rule30.HeadLift
open Packet Ruler
open HeadFuse (Pair)

def address (n : Nat) (z : Bool) :=
  if z then cut (n+1)-2 else cut (n+1)-1

def value (s : Nat) (z : Bool) := (belt s).testBit (if z then 28 else 29)

theorem frameStep (x : Row) (t : Nat) (j : Int) :
    frame x (t+1) j=(frame x t j ^^ (frame x t (j+1) || frame x t (j+2))) := by
  rw [add]
  change step (frame x t) (j+1)=_
  rw [step,Int.add_sub_cancel,show j+1+1=j+2 by omega]
  rfl

theorem nominal (s : Nat) (z : Bool) (l : value (s+14) false=false) :
    value s z=(value (s+14) z ^^ (if z then beat s else drive s)) := by
  have e : ∀ k : Fin 15,∀ b : Bool,value (k.val+14) false=false →
      value k.val b=(value (k.val+14) b ^^ (if b then beat k.val else drive k.val)) := by
    decide +kernel
  have a := e ⟨s%15,by omega⟩ z
  dsimp only at a
  simp only [value,beltMod,beltAdd,beat,drive,Nat.mod_mod] at a
  exact a l

variable {b : Pair} {n t : Nat} {z : Bool}

theorem before (b : Pair) (n t : Nat) (e : Quiet (input b) (cut (n+1)) (state (n+1)) t)
    (v : Bool) :
    frame (input b) t (address n v)=value (state (n+1)+t+14) v := by
  have q := intact b _ _ e
  rw [show state (n+1+1)+t=state (n+1)+t+14 by unfold state;omega] at q
  unfold address value
  cases v
  · simpa only [Bool.false_eq_true,↓reduceIte,
      show cut (n+1+1)+↑(29:Nat)=cut (n+1)-1 by unfold cut;omega] using
      (q 29 (by decide)).symm
  simpa only [↓reduceIte,show cut (n+1+1)+↑(28:Nat)=cut (n+1)-2 by unfold cut;omega] using
    (q 28 (by decide)).symm

theorem Tap.write (e : Tap b n t z) (v : Bool) :
    frame (input b) (t+1) (address n v) =
      (value (state (n+1)+t) v ^^ (v == z)) := by
  have m := before b n t e.1.1 false
  have u := e.2
  have low : value (state (n+1)+t+14) false=false := m.symm.trans u.1
  rw [frameStep,before _ _ _ e.1.1,nominal _ _ low]
  cases v
  · rw [show address n false+1=cut (n+1) by simp [address],
       show address n false+2=cut (n+1)+1 by unfold address;simp;omega]
    have a := u.2.2
    generalize frame (input b) t (cut (n+1))=c at *
    generalize frame (input b) t (cut (n+1)+1)=d at *
    generalize drive (state (n+1)+t)=g at *
    rw [low]
    rw [←a]
    cases c <;> cases d <;> cases g <;> rfl
  rw [show address n true+1=cut (n+1)-1 by unfold address;simp;omega,
      show address n true+2=cut (n+1) by simp [address],u.1,←u.2.1]
  generalize value (state (n+1)+t+14) true=c
  generalize frame (input b) t (cut (n+1))=d
  generalize beat (state (n+1)+t)=g
  cases c <;> cases d <;> cases g <;> rfl

theorem Tap.pair (e : Tap b n t z) :
    frame (input b) (t+1) (address n z)=(!value (state (n+1)+t) z) ∧
    frame (input b) (t+1) (address n (!z))=value (state (n+1)+t) (!z) := by
  rw [e.write,e.write]
  cases z <;> simp

end Rule30.HeadLift
