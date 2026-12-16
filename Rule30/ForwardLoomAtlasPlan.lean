import Rule30.ForwardLoomAtlas

/-! An ordinary scan followed by two increments and one high-bit flip
retains the new pair. Further pairs of high-bit flips preserve both bits.
The next input enters only on the last turn of the wait. -/
namespace Rule30.ForwardLoom.Atlas
open Braid.Scan

def modeAt (j : Nat) : Mode := if j=0 then .scan else if j≤2 then .count else .half
def script (w : Nat → Bool) : Braid.Scan.Plan where
  mode k := modeAt (loc k).2
  incoming k := if (loc k).2+1=gap (pick (loc k).1) then w ((loc k).1+3) else false

def pair (w : Nat → Bool) := (script w).core (w 0) (w 1) (w 2)
def pin (w : Nat → Bool) := (script w).pin (w 2)

variable {i j : Nat}

theorem control (w : Nat → Bool) (l : j<gap (pick i)) :
    (script w).mode (pick i+j)=modeAt j := by
  simp only [script,during (opening i) l]

theorem incoming (w : Nat → Bool) (l : j<gap (pick i)) :
    (script w).incoming (pick i+j)=
      if j+1=gap (pick i) then w (i+3) else false := by
  simp only [script,during (opening i) l]

theorem placed (w : Nat → Bool) (i : Nat) : pin w (pick i)=w (i+2) := by
  cases i with
  | zero => rfl
  | succ i =>
    have l := positive (pick i)
    rw [pin,pick,show pick i+gap (pick i)=pick i+(gap (pick i)-1)+1 by omega,
      Braid.Scan.Plan.pin,incoming _ (by omega),if_pos (by omega)]

theorem quiet (w : Nat → Bool) (h : 0<j) (l : j<gap (pick i)) :
    pin w (pick i+j)=false := by
  rw [pin,show pick i+j=pick i+(j-1)+1 by omega,Braid.Scan.Plan.pin,
    incoming _ (by omega),if_neg (by omega)]

theorem change (w : Nat → Bool) (l : j<gap (pick i)) :
    let p := pair w (pick i+j)
    let c := pin w (pick i+j)
    pair w (pick i+j+1)=(high (modeAt j) p.1 p.2 c,low (modeAt j) p.1 p.2 c) := by
  dsimp only [pair,pin]
  rw [Braid.Scan.Plan.core,control _ l]

theorem shifted (w : Nat → Bool) (i : Nat) :
    pair w (pick i+1)=((pair w (pick i)).2,w (i+2)) := by
  have h := change w (positive (pick i))
  simp only [Nat.add_zero,placed] at h
  exact h

theorem count (w : Nat → Bool) (h : 0<j) (u : j≤2) (l : j<gap (pick i)) :
    let p := pair w (pick i+j)
    pair w (pick i+j+1)=(p.1 ^^ p.2,!p.2) := by
  have t := change w l
  rw [quiet w h l,modeAt,if_neg (by omega),if_pos u] at t
  exact t

theorem half (w : Nat → Bool) (h : 2<j) (l : j<gap (pick i)) :
    let p := pair w (pick i+j)
    pair w (pick i+j+1)=(!p.1,p.2) := by
  have t := change w l
  rw [quiet w (by omega) l,modeAt,if_neg (by omega),if_neg (by omega)] at t
  simpa only [high,low,Bool.and_false,Bool.or_false,Bool.not_false,Bool.and_true] using t

theorem four (w : Nat → Bool) (l : 4≤gap (pick i)) :
    pair w (pick i+4)=pair w (pick i+1) := by
  rw [show pick i+4=pick i+3+1 by omega,half w (by decide) (by omega),
    show pick i+3=pick i+2+1 by omega,count w (by decide) (by decide) (by omega),
    show pick i+2=pick i+1+1 by omega,count w (by decide) (by decide) (by omega)]
  obtain ⟨x,y⟩ := pair w (pick i+1)
  cases x <;> cases y <;> rfl

theorem save (w : Nat → Bool) (l : 4+2*j≤gap (pick i)) :
    pair w (pick i+(4+2*j))=pair w (pick i+1) := by
  induction j with
  | zero => exact four w l
  | succ j ih =>
    rw [show pick i+(4+2*(j+1))=pick i+(4+2*j+1)+1 by omega,half w (by omega) (by omega),
      show pick i+(4+2*j+1)=pick i+(4+2*j)+1 by omega,half w (by omega) (by omega)]
    simp only [Bool.not_not,ih (by omega)]

theorem windows (w : Nat → Bool) (i : Nat) : pair w (pick i)=(w i,w (i+1)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have p : pair w (pick (i+1))=pair w (pick i+1) := by
      rw [pick]
      cases e : pick i with
      | zero => rfl
      | succ k =>
        have g : 4+2*waits (k+1)≤gap (pick i) := by rw [e,gap];omega
        have u := save w g
        rwa [e] at u
    rw [p,shifted,ih]

end Rule30.ForwardLoom.Atlas
