import Rule30.TrackSpoolCrossRun

/-!
Unfitted lanes. There is a single raw bit per letter and no other
change anywhere on the period-five line. Addresses decrease from
east to west. The position of every input bit is data-independent.
-/
namespace Rule30.TrackSpool.Clear
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def board (z : Int) (m : Nat) : Word → Row
  | [] => Pulse.base z
  | b::bs => fun i => if i=z-2 then b else board (z-↑(20*m:Nat)) m bs i

def center (z : Int) (m j : Nat) := z-↑(20*m*j:Nat)
def site (z : Int) (m j : Nat) := center z m j-2

variable {m j : Nat} {z : Int} {w : Word} {b : Bool}

theorem atSlot (z : Int) (m : Nat) (c : Bool) (w : Word) (i : Int) :
    board z m (c::w) i=if i=z-2 then c else board (z-↑(20*m:Nat)) m w i := rfl

theorem down (z : Int) (m j : Nat) :
    center z m (j+1)=center (z-↑(20*m:Nat)) m j := by
  unfold center
  rw [Nat.mul_succ,Int.natCast_add]
  omega

theorem stock (z : Int) (m i : Nat) :
    Pulse.base (center z m i)=Pulse.base z := by
  funext j
  rw [Pulse.base,Pulse.base,center,show 20*m*i=20*(m*i) by rw [Nat.mul_assoc]]
  exact decide_eq_decide.mpr (by omega)

theorem shade (z : Int) (m : Nat) :
    Pulse.base (z-↑(20*m:Nat))=Pulse.base z := by simpa [center] using stock z m 1

theorem unchanged (z : Int) (m : Nat) (w : Word) (i : Int)
    (l : ∀j<w.length,i≠site z m j) : board z m w i=Pulse.base z i := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    have u : i≠z-2 := by simpa [site,center] using l 0 (by simp)
    rw [atSlot,if_neg u,ih,shade]
    intro j a
    have h := l (j+1) (by simpa using a)
    rwa [site,down] at h

theorem mark (a : 0<m) (h : w[j]?=some b) :
    board z m w (site z m j)=b := by
  induction w generalizing z j with
  | nil => simp at h
  | cons c w ih =>
    cases j
    · simp [board,center,site,show c=b by simpa using h]
    rename_i j
    have p : 0<20*m*(j+1) := Nat.mul_pos (by omega) (by omega)
    rw [atSlot,if_neg (by unfold site center;omega),site,down]
    exact ih (by simpa using h)

theorem east (z : Int) (m : Nat) (w : Word) : Front.East (board z m w) z := by
  intro i u
  exact unchanged _ _ _ _ (by intro j _;unfold site center;omega)

theorem uniform (z : Int) (m : Nat) {bs : Word} (h : bs.count false=0) :
    board z m bs=Pulse.base z := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp at h
    funext i
    rw [atSlot,ih _ (by simpa using h),shade]
    split
    · rename_i e;rw [e,Pulse.base,decide_eq_true (by omega)]
    rfl

theorem head (z : Int) (m : Nat) (c : Bool) (bs : Word) (i : Int)
    (l : z-↑(20*m:Nat)-2<i) : board z m (c::bs) i=Front.initial z c i := by
  rw [atSlot,Front.initial,Window.setAt,unchanged _ _ _ _ (by intro j _;unfold site center;omega),shade]

theorem west (z : Int) (m : Nat) (w : Word) (i : Int) (l : i<center z m w.length-2) :
    board z m w i=Pulse.base z i := by
  apply unchanged
  intro j h
  have t := Nat.mul_le_mul_left (20*m) (Nat.le_of_lt h)
  unfold site center at *
  omega

theorem highSide (z : Int) (m : Nat) (b : Bool) (bs : Word) (i : Int) (l : i<z-2) :
    board z m (b::bs) i=board (z-↑(20*m:Nat)) m bs i := if_neg (by omega)

end Rule30.TrackSpool.Clear
