import Rule30.TrackSpoolSpindlePassLane

/-!
Disjoint initial lanes on a blank line. Each additional horizon
turn needs 24 sites per input symbol. The eight sites with the
literal data always have the same address within their lane.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option maxHeartbeats 4500000

def pitch (n : Nat) : Int := 24*↑n+8
def base (n : Nat) : Int := 24*↑n
def location (j : Int) (n r : Nat) := j+pitch n*↑r

def board (n : Nat) (j : Int) (i : Nat) : Word → Row
  | [] => fun _ => false
  | a::w => fun r =>
    if r<j-base n then false else
    if r<j then bits (schedule i 0 n) (j-1-r).toNat else
    if r<j+8 then (letter a).testBit (r-j).toNat else
      board n (j+pitch n) (i+1) w r

def load (n : Nat) (w : Word) := board n (base n) 0 w

def Bank (x : Row) (j : Int) (n i : Nat) (w : Word) :=
  ∀r a,w[r]?=some a → Lane x (location j n r) (i+r) 0 n a

variable {x y : Row} {j : Int} {i k n : Nat} {a : Bool} {w : Word}

theorem here (j : Int) (n : Nat) : location j n 0=j := by simp [location]

theorem there (j : Int) (n r : Nat) :
    location j n (r+1)=location (j+pitch n) n r := by
  rw [location,location,Int.natCast_succ,Int.mul_add,Int.mul_one];omega

theorem floor (j : Int) (n r : Nat) : j≤location j n r := by
  have l : 0≤pitch n*↑r := Int.mul_nonneg (by unfold pitch;omega) (by omega)
  unfold location
  omega

theorem head (n i : Nat) (j : Int) (a : Bool) (w : Word) :
    Lane (board n j i (a::w)) j i 0 n a := by
  rw [Lane,initial]
  constructor
  · intro r l
    simp only [board];rw [if_neg (by unfold base;omega),if_neg (by omega),if_pos (by omega),
      show (j+↑r-j).toNat=r by omega]
    rfl
  intro r l
  rw [size] at l
  simp only [board];rw [if_neg (by unfold base;omega),if_pos (by omega),
    show (j-1-(j-1-↑r)).toNat=r by omega]

theorem Lane.transfer (h : Lane x j i 0 n a)
    (c : ∀r,j-base n≤r → r<j+8 → y r=x r) : Lane y j i 0 n a := by
  constructor
  · intro r l
    rw [c _ (by unfold base;omega) (by omega)]
    exact h.1 r l
  intro r l
  have p := h.2 r l
  rw [size] at l
  rw [c _ (by unfold base;omega) (by omega)]
  exact p

theorem fit (n i : Nat) (j : Int) (w : Word) : Bank (board n j i w) j n i w := by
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
      apply (ih (i+1) (j+pitch n) r a h).transfer
      intro s l _
      have c := floor (j+pitch n) n r
      unfold pitch at c
      unfold base at l
      unfold pitch at l
      simp only [board];rw [if_neg (by unfold base;omega),if_neg (by omega),if_neg (by omega)]

theorem Bank.tail (h : Bank x j n i (a::w)) :
    Bank x (j+pitch n) n (i+1) w := by
  intro r b l
  have g := h (r+1) b l
  rwa [there,show i+(r+1)=i+1+r by omega] at g

theorem Bank.head (h : Bank x j n i (a::w)) : Lane x j i 0 n a := by
  have g := h 0 a rfl
  rwa [here,Nat.add_zero] at g

theorem outside (n i : Nat) (j : Int) (w : Word) (r : Int)
    (h : r<j-base n ∨ j-base n+pitch n*↑w.length≤r) :
    board n j i w r=false := by
  induction w generalizing i j with
  | nil => rfl
  | cons a w ih =>
    simp only [board]
    by_cases g : r<j-base n
    · rw [if_pos g]
    have l := h.resolve_left g
    rw [List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one] at l
    have u : 0≤pitch n*↑w.length := Int.mul_nonneg (by unfold pitch;omega) (by omega)
    have p : pitch n=base n+8 := rfl
    rw [if_neg g,if_neg (by omega),if_neg (by omega)]
    exact ih _ _ (Or.inr (by omega))

theorem installed (n : Nat) (w : Word) :
    Bank (load n w) (base n) n 0 w ∧
    ∀r,r<0 ∨ pitch n*↑w.length≤r → load n w r=false := by
  exact ⟨fit n 0 (base n) w,fun r l => outside n 0 (base n) w r (by omega)⟩

end Rule30.TrackSpool.Spindle.Pass
