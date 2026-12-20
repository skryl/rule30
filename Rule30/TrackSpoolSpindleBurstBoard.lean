import Rule30.TrackSpoolSpindleBurstLane

/-!
The full bank. Each lane contains its low-phase instructions,
the payload program and one input byte. All other cells start low.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option maxHeartbeats 4500000

def span (P : Word) (n : Nat) : Int := 24*↑n+39*(↑P.length+1)
def pitch (P : Word) (n : Nat) : Int := span P n+8
def location (P : Word) (j : Int) (n r : Nat) := j+pitch P n*↑r

def board (P : Word) (n : Nat) (j : Int) (i : Nat) : Word → Row
  | [] => fun _ => false
  | a::w => fun r =>
    if r<j-span P n then false else
    if r<j then StripPlan.bits (codes P i 0 n) (j-1-r).toNat else
    if r<j+8 then (letter a).testBit (r-j).toNat else
      board P n (j+pitch P n) (i+1) w r

def load (P : Word) (n : Nat) (w : Word) := board P n (span P n) 0 w

def Bank (P : Word) (x : Row) (j : Int) (n i : Nat) (w : Word) :=
  ∀r a,w[r]?=some a → Lane x (location P j n r) P (i+r) 0 n a

variable {P : Word} {x y : Row} {j : Int} {i k n : Nat} {a : Bool} {w : Word}

theorem here (P : Word) (j : Int) (n : Nat) : location P j n 0=j := by simp [location]

theorem there (P : Word) (j : Int) (n r : Nat) :
    location P j n (r+1)=location P (j+pitch P n) n r := by
  rw [location,location,Int.natCast_succ,Int.mul_add,Int.mul_one];omega

theorem floor (P : Word) (j : Int) (n r : Nat) : j≤location P j n r := by
  have l : 0≤pitch P n*↑r := Int.mul_nonneg (by unfold pitch span;omega) (by omega)
  unfold location
  omega

theorem head (P : Word) (n i : Nat) (j : Int) (a : Bool) (w : Word) :
    Lane (board P n j i (a::w)) j P i 0 n a := by
  rw [Lane,Pass.initial]
  constructor
  · intro r l
    simp only [board];rw [if_neg (by unfold span;omega),if_neg (by omega),if_pos (by omega),
      show (j+↑r-j).toNat=r by omega]
    rfl
  intro r l
  rw [size] at l
  simp only [board];rw [if_neg (by unfold span;omega),if_pos (by omega),
    show (j-1-(j-1-↑r)).toNat=r by omega]

theorem Lane.transfer (h : Lane x j P i 0 n a)
    (c : ∀r,j-span P n≤r → r<j+8 → y r=x r) : Lane y j P i 0 n a := by
  constructor
  · intro r l
    rw [c _ (by unfold span;omega) (by omega)]
    exact h.1 r l
  intro r l
  have p := h.2 r l
  rw [size] at l
  rw [c _ (by unfold span;omega) (by omega)]
  exact p

theorem fit (P : Word) (n i : Nat) (j : Int) (w : Word) : Bank P (board P n j i w) j n i w := by
  induction w generalizing i j with
  | nil => intro r a h;simp at h
  | cons b w ih =>
    intro r a h
    cases r with
    | zero =>
      have q : b=a := Option.some.inj h
      rw [here,Nat.add_zero,q]
      exact head ..
    | succ r =>
      rw [there,show i+(r+1)=i+1+r by omega]
      apply (ih (i+1) (j+pitch P n) r a h).transfer
      intro s l _
      have c := floor P (j+pitch P n) n r
      have g : pitch P n=span P n+8 := rfl
      simp only [board];rw [if_neg (by unfold span;omega),if_neg (by omega),if_neg (by omega)]

theorem Bank.tail (h : Bank P x j n i (a::w)) :
    Bank P x (j+pitch P n) n (i+1) w := by
  intro r b l
  have g := h (r+1) b l
  rwa [there,show i+(r+1)=i+1+r by omega] at g

theorem Bank.head (h : Bank P x j n i (a::w)) : Lane x j P i 0 n a := by
  have g := h 0 a rfl
  rwa [here,Nat.add_zero] at g

theorem outside (P : Word) (n i : Nat) (j : Int) (w : Word) (r : Int)
    (h : r<j-span P n ∨ j-span P n+pitch P n*↑w.length≤r) :
    board P n j i w r=false := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    simp only [board]
    by_cases g : r<j-span P n
    · rw [if_pos g]
    have l := h.resolve_left g
    rw [List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one] at l
    have u : 0≤pitch P n*↑w.length := Int.mul_nonneg (by unfold pitch span;omega) (by omega)
    have p : pitch P n=span P n+8 := rfl
    rw [if_neg g,if_neg (by omega),if_neg (by omega)]
    exact ih _ _ (Or.inr (by omega))

theorem installed (P : Word) (n : Nat) (w : Word) :
    Bank P (load P n w) (span P n) n 0 w ∧
    ∀r,r<0 ∨ pitch P n*↑w.length≤r → load P n w r=false := by
  exact ⟨fit P n 0 (span P n) w,fun r l => outside P n 0 (span P n) w r (by omega)⟩

end Rule30.TrackSpool.Spindle.Burst
