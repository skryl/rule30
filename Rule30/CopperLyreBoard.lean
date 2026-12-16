import Rule30.CopperLyreOnset

/-! Fixed periodic backgrounds and one independently changeable cell for every original letter. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

variable {w u : Word} {j i n : Nat}

/-- Each independent bit is shifted by two full widths. No bit is searched. -/
def pins (w : Word) := zeros (2*w.length) ++ w
def panel : Encoding := { Meet.code with data := fun w => Meet.code.data (pins w) }
def board (w : Word) := panel.row w
def atPin (w : Word) (j : Nat) := pos (2*w.length+j+1)

theorem installed (w : Word) : board w=Meet.code.row (pins w) := rfl

theorem entry (w : Word) (j : Nat) :
    board w (atPin w j)=(!slot w j) := by
  rw [installed,Meet.encoded,atPin,dataBit,slot,pins,List.getElem?_append_right
    (by simp [zeros]),show (zeros (2*w.length)).length=2*w.length by simp [zeros],
    Nat.add_sub_cancel_left]
  rfl

theorem other (a u : Word) (b : Bool) (i : Nat) (e : i≠a.length) :
    slot (a++(!b)::u) i=slot (a++b::u) i := by
  by_cases l : i<a.length
  · rw [slot,slot,List.getElem?_append_left l,List.getElem?_append_left l]
  rw [slot,slot,List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),show i-a.length=i-a.length-1+1 by omega]
  rfl

theorem oneChange (a u : Word) (b : Bool) :
    board (a++(!b)::u)=Copy.flip (board (a++b::u)) (atPin (a++b::u) a.length) := by
  let n := (a++b::u).length
  have f : (a++(!b)::u).length=n := by simp [n]
  funext z
  by_cases e : z=atPin (a++b::u) a.length
  · rw [e,Copy.flip,if_pos rfl,entry,show atPin (a++b::u) a.length=
      atPin (a++(!b)::u) a.length by unfold atPin;rw [f],entry]
    simp [slot,List.getElem?_append_right]
  rw [Copy.flip,if_neg e,installed,installed,Meet.encoded,Meet.encoded,Meet.initial,Meet.initial]
  have g : enabled (pins (a++(!b)::u)) z=enabled (pins (a++b::u)) z := by
    let k := (z-597).toNat/858
    rw [enabled,enabled,pins,pins,f]
    change (decide (0<k ∧ z=pos k) && slot (zeros (2*n)++(a++(!b)::u)) (k-1))=
      (decide (0<k ∧ z=pos k) && slot (zeros (2*n)++(a++b::u)) (k-1))
    by_cases c : 0<k ∧ z=pos k
    · rw [←List.append_assoc,←List.append_assoc,other (zeros (2*n)++a) u b (k-1)
        (by simp [zeros]; unfold atPin at e; intro t; exact e (c.2.trans
        (congrArg pos (by unfold n at t;omega))))]
    rw [decide_eq_false c];rfl
  rw [g]

theorem transmit (D : Nat) (e : w=zeros j++true::u) :
    Sent (Meet.code.row (zeros D++w)) (D+j+1) := by
  apply send
  have h : zeros D++w=zeros (D+j)++true::u := by
    rw [show zeros (D+j)=zeros (D)++zeros j by
      simp [zeros],List.append_assoc,←e]
  rw [h]
  refine ⟨by omega,?_,?_⟩
  · rw [slot,Nat.add_sub_cancel,List.getElem?_append_right (by simp [zeros]),
      show (zeros (D+j)).length=D+j by simp [zeros],Nat.sub_self];rfl
  intro i l
  rw [slot,List.getElem?_append_left (by simp [zeros];omega),zeros,
    List.getElem?_replicate_of_lt (by omega)];rfl

theorem choose (e : w=zeros j++true::u) :
    Sent (board w) (2*w.length+j+1) := transmit _ e

theorem motionless (D : Nat) (n : Nat) : Meet.code.row (zeros D++zeros n)=bare := by
  apply Meet.empty
  intro i
  simp only [slot,zeros,List.replicate_append_replicate,List.getElem?_replicate]
  split <;> rfl

theorem rest (n : Nat) : board (zeros n)=bare := motionless _ n

end Rule30.Copper.Lyre
