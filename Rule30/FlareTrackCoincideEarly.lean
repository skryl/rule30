import Rule30.FlareTrackCoincideReplay

/-! Checking an alternative early third pin and a permanent quiet set. Both incoming bits are followed at every computation step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

variable {u d : Nat} {A B : Nat → Nat}

def present (x : Row) (m t v : Nat) := v.testBit (word (run x t) (siteAt m) 16)=true

/-- Pull back a finite implication. A marks an allowed shortcut.
Otherwise B is compulsory and all right continuations advance. -/
def pull (A B : Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 =>
    let t := 10-k
    A t ||| (B t &&& pre 16 (bit (clock t-1)) (pull A B z k))

theorem checked (h : Armed x m) (c : present x m 0 (pull A B z 11))
    (a : ∀i<11,¬present x m i (A i)) :
    present x m 11 z ∧ ∀i<11,present x m i (B i) := by
  have progress : ∀i<11,present x m i (pull A B z (11-i)) →
      present x m i (B i) ∧ present x m (i+1) (pull A B z (11-(i+1))) := by
    intro i u e
    have q := a i u
    unfold present at e q
    rw [show 11-i=10-i+1 by omega,pull,show 10-(10-i)=i by omega,Nat.testBit_or,
      Bool.eq_false_iff.mpr q,Bool.false_or,Nat.testBit_and,Bool.and_eq_true] at e
    refine ⟨e.1,?_⟩
    have f := Center.Masks.word_next (run x i) (siteAt m-1) 16
    have r := (reached h (t:=i) (by omega)).1 (siteAt m-1) (by omega)
    rw [Int.sub_add_cancel,r,show clock i+(siteAt m-1-siteAt m)=clock i-1 by omega] at f
    rw [present,run,f,show 11-(i+1)=10-i by omega]
    exact pre_bit _ _ (short ..) (by rw [crop];exact e.2)
  have r : ∀i≤11,present x m i (pull A B z (11-i)) := by
    intro i u
    induction i with
    | zero => exact c
    | succ i ih => exact (progress i (by omega) (ih (by omega))).2
  exact ⟨r 11 (by decide),fun i u => (progress i u (r i (by omega))).1⟩

def polarity (k : Nat) (b : Bool) := if b then full 16 ^^^ zeroes 16 k else zeroes 16 k

theorem atBit (k : Nat) (l : k<16) :
    present x m t (polarity k b) ↔ run x t (siteAt m+↑k)=b := by
  have a := short (run x t) (siteAt m) 16
  cases b <;> simp only [present,polarity,if_true,if_false,Bool.false_eq_true,Nat.testBit_xor,
    full_bit,decide_eq_true a,zeroes_bit l a,word_bit _ _ l] <;> simp

def except (b : Bool) (t : Nat) :=
  if t=0 then polarity 6 false else if t=1 then polarity 6 false else
  if t=3 then polarity 4 (!b) else 0

def proves (b : Bool) (t : Nat) :=
  if t=5 then polarity 2 (!b) else full 16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem certificate (b : Bool) :
    ready &&& pull (except b) (proves b) (full 16) 11 = ready := by
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
