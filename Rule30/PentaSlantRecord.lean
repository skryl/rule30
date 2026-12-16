import Rule30.PentaSlantClock

/-! A contact links one raw four-command frame to its actual FIFO
write and, after the first sweep, to the literal generated output.
Skipped writes have a zero tag. Read times are the first departures
of the corresponding moving seams. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance
set_option Elab.async false

def address (w : Word) (i : Nat) := 4*i+(tape w (4*i)).length

def SourceAt (w : Word) (i : Nat) (raw data : Word) :=
  (∃ old,tape w (4*i)=raw++old ∧ tape w (4*i+4)=old++data) ∧
  (∃ future,tape w (address w i)=data++future)

theorem syntaxAt (x b : Bool) (i : Nat) (w p r : Word) (a : p.length=4*i)
    (h : w=p++(frame x b++r)) : SourceAt w i (frame x b) (report x b) := by
  let tail := r++produced (highs 0 p)
  have e : tape w (4*i)=frame x b++tail := by
    have g := block w 0 p (frame x b++r) h
    rwa [Nat.zero_add,a,List.append_assoc] at g
  have j : tape w (4*i+4)=tail++report x b := by
    have g := block w (4*i) (frame x b) tail e
    rw [show (frame x b).length=4 by rfl,highFrame _ _ _ (by omega)] at g
    rw [g]
    cases x <;> cases b <;> rfl
  refine ⟨⟨tail,e,j⟩,⟨produced (highs (4*i+4) tail),?_⟩⟩
  rw [address,e,List.length_append,show (frame x b).length=4 by rfl,←Nat.add_assoc]
  exact block _ _ _ _ j

def label (z : Row) (j : Int) (x : Bool) (t : Nat) :=
  run z t (j+↑t+↑(tag x))
def value (z : Row) (j : Int) (x : Bool) (t : Nat) :=
  run z t (j+↑t+↑(digit x))
def emitted (z : Row) (j : Int) (x : Bool) (t : Nat) :=
  visible (run z t) (j+↑t) x
def heads (z : Row) (j : Int) (x : Bool) (i : Nat) :=
  read (run z (command x i)) (j+↑(command x i)) (rawAt x)
def toggle (z : Row) (j : Int) (x : Bool) (s t : Nat) :=
  let y := run (change z s (j+↑s+↑(digit x))) (t-s)
  (y (j+↑t+↑(digit x)),y (j+↑t+↑(tag x)))

structure Contact (z : Row) (w : Word) (j : Int) (i n : Nat) (x b : Bool) (t : Nat) : Prop where
  order : command x i<written x i ∧ written x i<34*(i+1) ∧ 34*(i+1)≤34*n ∧ 34*n<t
  trigger : ∀s,broken z (j+8280) s ↔ s=t
  original : heads z j x i=frame x b
  high : value z j x (command x i)=b
  issueCell : value z j x (written x i)=b
  readCell : value z j x t=b
  passage : emitted z j x (written x i)=emitted z j x t
  valid : label z j x (written x i)=b ∧ label z j x t=b
  printed : read (run z t) (j+↑t) (outAt x)=triple x b
  actual : SourceAt w i (heads z j x i) (emitted z j x t)
  writeFlip : toggle z j x (command x i) (written x i)=(!b,b)
  wholeFlip : toggle z j x (command x i) t=(!b,b)
  readFlip : toggle z j x (written x i) t=(!b,b)

theorem contact (k : Nat) (u : Word) (x b : Bool) (v : Word)
    (w : Word) (i n : Nat) (l : i<n) (d : (lead n).length≤u.length)
    (a : SourceAt w i (frame x b) (report x b)) :
    Contact (slot k u (polarity x b) v) w (laneAt k u v) i n x b (release u) := by
  obtain g := separate x i n l u d
  have h : release u<crossing u+48 := by unfold release;omega
  have e := originals k u x b v (command x i) (by omega) (initialPhase _ _)
  obtain ⟨y,z⟩ := laterPhase x i u
  obtain ⟨_,p,q,r⟩ := issued k u x b v (written x i) (by omega) y
  obtain ⟨f,j,o,m⟩ := issued k u x b v (release u) h z
  have h0 : heads (slot k u (polarity x b) v) (laneAt k u v) x i=frame x b := e.1
  have h1 : emitted (slot k u (polarity x b) v) (laneAt k u v) x (release u)=report x b := m
  refine ⟨g,event _ _ _ _,h0,e.2,q,o,r.trans m.symm,⟨p,j⟩,f,?_,?_,?_,?_⟩
  · rwa [h0,h1]
  · have s := edit k u x b v (command x i) (written x i) (by omega) (by omega) y
    exact Prod.ext s.1 s.2
  · have s := edit k u x b v (command x i) (release u) (by omega) h z
    exact Prod.ext s.1 s.2
  have s := edit k u x b v (written x i) (release u) (by omega) h z
  exact Prod.ext s.1 s.2

end Rule30.Penta.Slant
