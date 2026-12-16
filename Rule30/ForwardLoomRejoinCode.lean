import Rule30.ForwardLoomRejoinTail
import Rule30.WatchRelayCode

/-! One finite seed for a storage choice followed by an arbitrary
word of further inputs. The left and right periods are common. -/
namespace Rule30.ForwardLoom.Rejoin
open Seam Watched.Control

def rest (w : Word) := control program (tape (script w))
def input (b : Bool) (w : Word) := Recall.fromTape (lead b) 208 (rest w)
def west (b : Bool) (w : Word) :=
  Recall.pre (Recall.frames (lead b)) (Recall.pre (Recall.wait 208) (rest w))
def width (w : Word) := 31*879+310*(w.length+1)
def code := FeedRail.encoding (fun _ => 0) (fun u => width u.tail)
  (fun u => west (u.head?.getD false) u.tail) (fun _ => 106)

theorem length (b : Bool) : (lead b).length=63 := Recall.counts _ _ _

theorem size (w : Word) : (script w).length=20*(w.length+1) := duration _

theorem tail (b : Bool) (w : Word) : Wall (west b w) (width w) := by
  have h : Wall (tape (script w)) (span (script w)) :=
    fixed _ (by rw [size];omega)
  have v := h.extend (by rw [span,size];omega) program
  have u := v.pre (Recall.wait 208) (by rw [Recall.wait,List.length_replicate])
  have t := u.pre (Recall.frames (lead b)) (by rw [Recall.size];omega)
  rw [count,show span (Recall.wait 208)=31*104 by rw [span,Recall.wait,List.length_replicate],span,span,
    Recall.size,length,size] at t
  rw [west,width,rest]
  intro i
  apply Eq.trans _ (t i)
  congr 1
  omega

theorem installed (b : Bool) (w : Word) : code.row (b::w)=input b w := by
  have e := FeedRail.encoded (fun _ => 0) (fun u => width u.tail)
    (fun u => west (u.head?.getD false) u.tail) (fun _ => 106) (b::w) (tail b w)
  rw [code,e]
  funext i
  rw [FeedRail.shift]
  change input b w (i-0)=input b w i
  rw [Int.sub_zero]

end Rule30.ForwardLoom.Rejoin
