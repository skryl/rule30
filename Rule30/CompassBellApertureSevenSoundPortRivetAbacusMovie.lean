import Rule30.CompassBellApertureSevenSoundPortRivetAbacusAdvance

/-! A family of comparison histories. Every intervention is one
bit at the current tail payload. The all-false choice is ordinary
Rule 30. The final display has a fixed position, independent of
the length parameter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Tally (Data unequal)
open Compass.Pulse (Word)

abbrev Flips := Nat → Bool

def parity (g : Bool) (f : Flips) : Nat → Bool
  | 0 => g
  | j+1 => parity g f j ^^ f j

def admitted (x : Row) (m : Nat) (f : Flips) : Nat → Row
  | 0 => run x (request m 0)
  | j+1 => run (action (admitted x m f j) (place m j) (f j)) 2064

def chosenRow (x : Row) (m : Nat) (f : Flips) (j : Nat) :=
  action (admitted x m f j) (place m j) (f j)

def frame (m t : Nat) := min m ((t-request m 0)/2064)
def movie (x : Row) (m : Nat) (f : Flips) (t : Nat) :=
  if t<request m 0 then run x t else
    run (chosenRow x m f (frame m t)) (t-request m (frame m t))

def ordinary : Flips := fun _=>false

variable {x : Row} {p : Data} {w : Word} {m i j t : Nat} {f : Flips}

theorem timing (v : Good m) (l : j≤m) :
    request m j=request m 0+2064*j := by
  have a := (requestForm v l).1
  have b := (requestForm v (j:=0) (by omega)).1
  unfold hops at *
  omega

theorem timingNext (v : Good m) (l : j<m) :
    request m (j+1)=request m j+2064 ∧ place m (j+1)=place m j-656 := by
  rw [timing v (j:=j) (by omega),timing v (j:=j+1) l]
  unfold place hops
  constructor <;> omega

theorem last (v : Good m) :
    request m m+158=reach m+29 ∧ place m m=0 := by
  have e := (requestForm v (j:=m) (by omega)).1
  unfold place hops at *
  constructor <;> omega

theorem Install.armed (h : Install x p w) (v : Good w.length)
    (f : Flips) (l : j≤w.length) :
    Armed (admitted x w.length f j) (place w.length j) (parity (unequal p) f j) := by
  induction j with
  | zero => exact h.available v (by omega)
  | succ j ih =>
    rw [admitted,parity,(timingNext v l).2]
    exact (ih (by omega)).next _

theorem inside (v : Good m) (l : j≤m) (a : i<2064 ∨ j=m) :
    movie x m f (request m j+i)=run (chosenRow x m f j) i := by
  have r := timing v l
  have z : frame m (request m j+i)=j := by
    unfold frame
    rcases a with s|s <;> omega
  rw [movie,if_neg (by omega),z,Nat.add_sub_cancel_left]

theorem onFrame (x : Row) (f : Flips) (v : Good m) (l : j≤m) :
    movie x m f (request m j)=chosenRow x m f j :=
  inside v l (i:=0) (.inl (by decide))

theorem after (v : Good m) (i : Nat) :
    movie x m f (request m m+i)=run (chosenRow x m f m) i :=
  inside v (by omega) (.inr rfl)

theorem ordinaryParity (g : Bool) (j : Nat) : parity g ordinary j=g := by
  induction j with
  | zero => rfl
  | succ j ih => simp [parity,ordinary,ih]

theorem unchanged (v : Good m) (l : j≤m) :
    chosenRow x m ordinary j=run x (request m j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change run (chosenRow x m ordinary j) 2064=_
    rw [ih (by omega),←run_add,(timingNext v l).1]

theorem natural (x : Row) (v : Good m) : movie x m ordinary=run x := by
  funext t
  rw [movie]
  split
  · rfl
  have a : frame m t≤m := Nat.min_le_left _ _
  have e := timing v a
  rw [unchanged v a,←run_add,Nat.add_sub_of_le (by unfold frame at *;omega)]

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
