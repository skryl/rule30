import Rule30.TrackSpoolSpindlePassRead

/-!
A final pilot slot carries a physical phase site. Its ordinal is
the initial letter count, so the same keep and drop rule changes
the phase on precisely the first odd-length thinning. No timing
or length arithmetic is required at readout to select the phase.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxHeartbeats 4200000

def row (n : Nat) (w : Word) := load n (w++[false])
def pilot (n k c : Nat) := axis (location (base n) n c) k
def phaseX (x : Row) (n k c : Nat) := !frame x (14*k) (pilot n k c+7)
def phaseY (x : Row) (n k c : Nat) := !frame x (14*k+7) (pilot n k c-14+9)

def readFirst (x : Row) (n k c : Nat) : CTS.Config Track.Fixed.source :=
  ⟨Weave.slot (phaseX x n k c),Xword x (base n) n k c⟩
def readSecond (x : Row) (n k c : Nat) : CTS.Config Track.Fixed.source :=
  ⟨Weave.slot (phaseY x n k c),Yword x (base n) n k c⟩

variable {x : Row} {j : Int} {n k m : Nat} {w : Word}

theorem mounted (n : Nat) (w : Word) :
    Bank (row n w) (base n) n 0 w ∧
    Lane (row n w) (location (base n) n w.length) w.length 0 n false ∧
    ∀r,r<0 ∨ pitch n*↑(w.length+1)≤r → row n w r=false := by
  obtain ⟨h,l⟩ := installed n (w++[false])
  constructor
  · intro i a g
    have p : i<w.length := by
      by_cases e : i<w.length
      · exact e
      rw [List.getElem?_eq_none (by omega)] at g
      contradiction
    exact h i a (by rw [List.getElem?_append_left p,g])
  have q := h w.length false (by rw [List.getElem?_append_right (Nat.le_refl _)];simp)
  rw [Nat.zero_add] at q
  rw [List.length_append,show [false].length=1 by rfl] at l
  exact ⟨q,l⟩

theorem Letter.phase (h : Letter x j (select w.length k false)) :
    (!x (j+7))=decide (¬2^k∣w.length) := by
  have z : x (j+7)=(ink (select w.length k false)).testBit 7 := h 7 (by decide)
  rw [z,select]
  split
  · rename_i p
    rw [decide_eq_false (not_not_intro p)]
    rfl
  rename_i p
  rw [decide_eq_true p]
  rfl

theorem high (l : w.length=2^k*m) :
    (¬2^(k+1)∣w.length) ↔ m%2=1 := by
  rw [l,Nat.pow_succ]
  have f : 2^k*2∣2^k*m ↔ 2∣m := by
    constructor
    · rintro ⟨r,h⟩
      rw [Nat.mul_assoc] at h
      exact ⟨r,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h⟩
    rintro ⟨r,h⟩
    exact ⟨r,by rw [h,Nat.mul_assoc]⟩
  rw [f]
  omega

theorem phases (u : k<n) (l : w.length=2^k*m) :
    phaseX (row n w) n k w.length=false ∧
    phaseY (row n w) n k w.length=false ∧
    phaseX (row n w) n (k+1) w.length=decide (m%2=1) := by
  have h := (mounted n w).2.1
  have c := (h.run (Nat.le_of_lt u)).1.phase
  have d := (h.run u).1.phase
  have r := (h.literal u).2.1
  have p : 2^k∣w.length := ⟨m,l⟩
  rw [select,if_pos p] at r
  rw [decide_eq_false (not_not_intro p)] at c
  have a := high l
  have v : decide (¬2^(k+1)∣w.length)=decide (m%2=1) := by simp only [a]
  rw [v] at d
  have q := r 9 (by decide)
  refine ⟨c,?_,d⟩
  change (!frame (row n w) (14*k+7) (axis (location (base n) n w.length) k-14+↑(9:Nat)))=false
  rw [q]
  rfl

end Rule30.TrackSpool.Spindle.Pass
