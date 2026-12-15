import Rule30.ForwardKnockWrite

/-!
The arm pulse follows every ordinary read at the current width.
On empty it falls inside the first long leg after the meeting.
At the next return the front pair differs from 01.
-/
namespace Rule30.ForwardKnock
open Rotor.Front.Pair.Compass
open Queue (data budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast AtLevel)
open ForwardRhythm (Read Hit End Edge Track Active Signal unit eight last)
open ForwardLocal (now rate)
open ForwardBeat (raw see clear first)

def CheckRead (d : Nat) (z : Edge) (e : Hit) :=
  ∃ r, Signal d z 1 r ∧ now d e.port.pose<r ∧ r<first d e

variable {p : Program} {O n d r : Nat} {w : Word} {i : Int} {e : Hit}
  {z : Edge} {x : Desk}

theorem CheckRead.first (h : CheckRead d z e) (l : Read d x i e)
    (v : Signal d z 1 r) :
    First r (first d e) (pass (now d e.port.pose) i (-1)) (pass (now d e.port.pose) 0 8) := by
  obtain ⟨_,m,a,b⟩ := h
  obtain rfl := v.unique m
  exact reading l a b

theorem before (g : Track p O n w z) (h : Active p O true n w x i)
    (v : Read (data p).length x i e) (l : Signal (data p).length z 1 r) :
    now (data p).length (e.out (data p).length)<r := by
  obtain ⟨_,_,k,a,b,c⟩ := ForwardBeat.split g
  obtain rfl := l.unique c
  have q := ForwardBeat.reading g h v k
  have j := g.early
  omega

theorem terminal (g : Track p O n [] z) (h : End p O true n x i)
    (v : Read (data p).length x i e) :
    let d := (data p).length
    CheckRead d z e ∧ see d e.port.pose (first d e)≠clear := by
  obtain ⟨_,m,_,a,_,k,_⟩ := h.stop
  obtain rfl := v.unique m
  obtain ⟨u,_,c,l,_⟩ := ForwardBeat.meeting g h v
  obtain ⟨_,_,b,_,_,s⟩ := ForwardBeat.split g
  obtain ⟨rfl,rfl,_⟩ := b.unique u
  refine ⟨⟨_,s,c,l⟩,?_⟩
  have z' : AtLevel (last true n+e.long) (3*n+2) := by
    refine ⟨25,?_⟩
    rw [a,eight,last,unit,Nat.pow_add 2 (3*n) 2]
    change 140*2^(3*n)+8*(8*2^(3*n))=_
    omega
  have r := ForwardBeat.struck (ForwardRhythm.freeze k e.long z')
  rw [see,first,Nat.add_sub_cancel_left]
  simp only [raw,coast,Nat.add_sub_cancel_left,Ruler.origin] at r
  exact r

end Rule30.ForwardKnock
