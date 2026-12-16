import Rule30.QueueVetoRidgeTape

/-! The selected rank is sampled twice on the same moving ray.
It carries the requested symbol when command 3 writes it, and
again when it reaches the head of the growing queue. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

def writeTime (a b : Bool) (w : Word) := Needle.due 3 (stamp a b w 4).extent
def readTime (a b : Bool) (w : Word) (j : Nat) := (stamp a b w (slot a b j)).date
def axis (a b : Bool) (w : Word) (j : Nat) := (install a b w).rank (slot a b j)
def site (a b : Bool) (w : Word) (j t : Nat) := axis a b w j + ↑t
def value (a b : Bool) (w : Word) (j t : Nat) :=
  run (install a b w).raw t (site a b w j t)

variable (a b : Bool) (w : Word) {j : Nat} {v : Bool}

theorem masks (h : (code w)[j]?=some v) (l : answer a b=false) :
    value a b w j (writeTime a b w)=v := by
  have e := inExtent a b w h l
  have g : 2^(slot a b j+1) ∣ writeTime a b w := by
    unfold writeTime Needle.due
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 e) _
  refine ((clock a b w _ _ e _ g).1).trans ?_
  rw [scene,Ruler.origin]
  exact present a b w h

theorem read (h : (code w)[j]?=some v) (l : answer a b=false) :
    value a b w j (readTime a b w j)=v := by
  have e := heads a b w (slot a b j) (live a b w l _)
  rw [queued a b w h l] at e
  exact e

theorem times (l : answer a b=false) (j : Nat) :
    (stamp a b w 3).date<writeTime a b w ∧ writeTime a b w<readTime a b w j := by
  have h := order _ _ _ 3 (live a b w l 3)
  have g := sequence a b w l (i:=4) (k:=slot a b j) (by unfold slot;omega)
  exact ⟨h.1,Nat.lt_of_lt_of_le h.2 g⟩

theorem remote (j : Nat) : axis a b w j < -844 :=
  (install a b w).safe (by unfold slot;omega)

theorem stored (h : (code w)[j]?=some v) (l : answer a b=false) :
    (install a b w).raw (axis a b w j)=v ∧
    (stamp a b w 3).date<writeTime a b w ∧
    value a b w j (writeTime a b w)=v ∧
    writeTime a b w<readTime a b w j ∧
    value a b w j (readTime a b w j)=v :=
  ⟨present a b w h,(times _ _ _ l j).1,masks a b w h l,
    (times _ _ _ l j).2,read a b w h l⟩

theorem rawSymbol {v : Bool} {j : Nat} (h : w[j]?=some v) :
    (code w)[2*j+1]?=some v := by
  induction w generalizing j with
  | nil => simp at h
  | cons x w ih =>
    cases j with
    | zero => simpa [code] using h
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [code,show 2*(j+1)+1=2*j+1+1+1 by omega,List.getElem?_cons_succ,
        List.getElem?_cons_succ,ih h]

theorem physical (h : w[j]?=some v) (l : answer a b=false) :
    value a b w (2*j+1) (writeTime a b w)=v ∧
    writeTime a b w<readTime a b w (2*j+1) ∧
    value a b w (2*j+1) (readTime a b w (2*j+1))=v :=
  (stored a b w (rawSymbol w h) l).2.2

end Rule30.QueueVeto.Ridge
