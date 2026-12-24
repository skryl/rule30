import Rule30.BobbinRelayRailTwinStageTurnGatedParityPulse

/-!
After the terminal word, two bit masks cover every continuation of the unknown eastern inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {n i t : Nat} {p b c : Bool}

def Ready (x : Tape) (n : Nat) (p b : Bool) :=
  2≤n ∧ drop x n=strip p ∧ Future x n (lead b)

def spread (u : Strip) : Nat → Strip
  | 0 => u
  | t+1 => Range.advance (spread u t)

def picture (p b : Bool) (t : Nat) :=
  spread (Range.pack (Repeat.manyBits (lead b).reverse (packed p)) 128) (t-9)

theorem held {l : Nat} {s : Strip} (h : Range.Inside x l 128 s) (t : Nat) :
    Range.Inside (steps x t) l 128 (spread s t) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [steps,spread];exact ih.step

theorem bound (a : Ready x n p b) (g : 9≤t) :
    Range.Inside (steps x t) (n-2) 128 (picture p b t) := by
  obtain ⟨v,z,w⟩ := a
  have l : (lead b).length=9 := by cases b <;> rfl
  rw [Future,l] at w
  have h : Window (steps x 9) (n-2+2) (128+2)
      (Repeat.manyBits (lead b).reverse (packed p)).testBit := by
    intro i e
    rw [Nat.sub_add_cancel v]
    change drop (steps x 9) n i=_
    rw [Repeat.before,w,z,fillLocalMany (low p) _ _ e,Repeat.many_ok]
  have r := held (Range.inside h) (t-9)
  rw [←steps_add,Nat.add_sub_of_le g] at r
  exact r

theorem read (a : Ready x n p b) (g : 9≤t) (l : i<130)
    (e : Range.readCell (picture p b t) i=(c,!c)) :
    steps x t (n+i)=c := by
  have z := bound a g i l
  rw [e,Nat.sub_add_cancel a.1] at z
  cases c <;> simp [Growth.fits] at z <;> assumption

theorem extended (a : Ready x n p b) (t : Nat) :
    tail (drop (steps x t) n) (51+2*t) (p ^^ odd t) := by
  have v := far (outside _ p : tail (strip p) 51 p) (trace (steps x t) n t)
  rw [size] at v
  rw [Repeat.before,a.2.1]
  exact v

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
