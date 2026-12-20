import Rule30.TrackSpoolSpindleReelCause

/-!
Finite bank with a uniform budget of continuation instructions per
lane. The compiler chooses the budget and each ordinal's controls.
Changing the input changes only the literal X byte in that lane.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter select)
open Burst (Symbol odd padding)
open Ruler (frame)
set_option maxHeartbeats 4000000

structure Plan where
  width : Nat
  ops : Nat → List Op
  size : ∀i,(ops i).length=width

def span (P : Word) (n m : Nat) := 24*n+39*(P.length+1)+39*m
def pitch (P : Word) (n m : Nat) := span P n m+8
def atLane (P : Word) (n m i : Nat) : Int := ↑(span P n m)+↑(pitch P n m)*↑i
def padded (w : Word) (n : Nat) := w++List.replicate (padding n+1) false

def cells (P : Word) (n : Nat) (D : Plan) (i : Nat) (b : Bool) (r : Nat) :=
  if r<span P n D.width then
    StripPlan.bits (codes P i 0 n (D.ops i)) (span P n D.width-1-r)
  else (letter b).testBit (r-span P n D.width)

def board (P : Word) (n : Nat) (D : Plan) (w : Word) : Row := fun r =>
  if r<0 then false else
  let p := pitch P n D.width
  let i := r.toNat/p
  match (padded w n)[i]? with
  | none => false
  | some b => cells P n D i b (r.toNat%p)

/-- The physical pitch can leave space for additional upstream gates. -/
def Bank (x : Row) (P : Word) (n : Nat) (D : Plan) (w : Word) (m : Nat := D.width) :=
  ∀i b,(padded w n)[i]?=some b →
    Lane x (atLane P n m i) P i 0 n b (D.ops i)

variable {P w : Word} {D : Plan} {x : Row} {n i r : Nat} {b : Bool}

theorem pitchPos (P : Word) (n m : Nat) : 0<pitch P n m := by unfold pitch;omega

theorem cell (P : Word) (D : Plan) (h : (padded w n)[i]?=some b)
    (l : r<pitch P n D.width) :
    board P n D w (↑(r+pitch P n D.width*i):Int)=cells P n D i b r := by
  have p : (↑(r+pitch P n D.width*i):Int).toNat=r+pitch P n D.width*i := by omega
  rw [board,if_neg (by omega),p]
  simp only [Nat.add_mul_div_left _ _ (pitchPos ..),Nat.div_eq_of_lt l,Nat.zero_add,h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem installed (P w : Word) (n : Nat) (D : Plan) : Bank (board P n D w) P n D w := by
  intro i b h
  constructor
  · rw [Pass.initial]
    intro r l
    rw [atLane,show (↑(span P n D.width):Int)+↑(pitch P n D.width)*↑i+↑r=
      ↑(r+span P n D.width+pitch P n D.width*i:Nat) by
        simp only [Int.natCast_add,Int.natCast_mul];omega,
      cell P D h (by unfold pitch;omega),cells,if_neg (by omega),Nat.add_sub_cancel]
    rfl
  intro r l
  rw [size,D.size] at l
  have z : r<span P n D.width := l
  rw [atLane,show (↑(span P n D.width):Int)+↑(pitch P n D.width)*↑i-1-↑r=
    ↑(span P n D.width-1-r+pitch P n D.width*i:Nat) by
      simp only [Int.natCast_add,Int.natCast_mul];omega,
    cell P D h (by unfold pitch;omega),cells,if_pos (by omega),
    show span P n D.width-1-(span P n D.width-1-r)=r by omega]

theorem exterior (P w : Word) (n : Nat) (D : Plan) (j : Int)
    (l : j<0 ∨ ↑((padded w n).length*pitch P n D.width:Nat)≤j) :
    board P n D w j=false := by
  rw [board]
  split
  · rfl
  rename_i h
  have u : (padded w n).length≤j.toNat/pitch P n D.width := by
    rw [Nat.le_div_iff_mul_le (pitchPos ..)]
    omega
  simp only [List.getElem?_eq_none u]

theorem inside (i : Nat) (g : w[i]?=some b) : i<w.length := by
  by_cases p : i<w.length
  · exact p
  rw [List.getElem?_eq_none (by omega)] at g
  contradiction

variable {m : Nat}

theorem Bank.get (h : Bank x P n D w m) (g : w[i]?=some b) :
    Lane x (atLane P n m i) P i 0 n b (D.ops i) :=
  h i b (by rw [padded,List.getElem?_append_left (inside _ g),g])

theorem Bank.spare (h : Bank x P n D w m) (g : i≤padding n) :
    Lane x (atLane P n m (w.length+i)) P (w.length+i) 0 n false
      (D.ops (w.length+i)) :=
  h (w.length+i) false (by rw [padded,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by rw [List.length_replicate];omega),
    List.getElem_replicate])

end Rule30.TrackSpool.Spindle.Reel
