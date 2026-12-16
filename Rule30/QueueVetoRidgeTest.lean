import Rule30.QueueVetoRidgeParse

/-! Change just one sampled mask after the write-side observation.
All earlier-numbered ranks remain identical forever. The selected
rank gives the opposite bit when it reaches the head, even after
an exponentially long delay. No edit is made on an ordinary run. -/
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

def altered (a b : Bool) (w : Word) (j : Nat) : Row := fun x =>
  let r := run (row a b w) (writeTime a b w)
  if x=site a b w j (writeTime a b w) then !(r x) else r x

def diagnostic (a b : Bool) (w : Word) (j t : Nat) :=
  run (altered a b w j) (t-writeTime a b w)

variable (a b : Bool) (w : Word)

theorem margin (l : answer a b=false) (j : Nat) :
    writeTime a b w+2^(902+extra a b+4*w.length)≤readTime a b w j := by
  refine Nat.le_trans ?_ (sequence a b w l (i:=4) (k:=slot a b j) (by unfold slot;omega))
  rw [writeTime,Needle.due,←length _ _ _ l]
  generalize f : stamp a b w 4=z
  have g : z=Needle.book (scene a b w 0) 4 (tape a b w 4) :=
    f.symm.trans (appointment _ _ _ _ (fun k _ => live _ _ _ l _))
  rw [g,Needle.book]
  dsimp only [Needle.base]
  omega

theorem trail (j t : Nat) (h : writeTime a b w≤t) :
    Rightmost (diagnostic a b w j t) (run (row a b w) t) (site a b w j t) := by
  have e : Rightmost (altered a b w j) (run (row a b w) (writeTime a b w))
      (site a b w j (writeTime a b w)) := by
    constructor
    · simp [altered]
    intro x g
    exact if_neg (by omega)
  have g := e.after (t-writeTime a b w)
  rw [←run_add,Nat.add_sub_of_le h,site,
    show axis a b w j+↑(writeTime a b w)+↑(t-writeTime a b w:Nat)=site a b w j t by
      unfold site;omega] at g
  exact g

theorem earlier {k j t : Nat} (s : k<slot a b j) (l : writeTime a b w≤t) :
    diagnostic a b w j t ((install a b w).rank k+↑t)=scene a b w t k := by
  have h := (install a b w).nonincreasing (j:=k+1) (k:=slot a b j) (by omega)
  have g := (install a b w).decrease k
  exact (trail a b w j t l).2 _ (by unfold site axis;omega)

theorem reversal {j : Nat} {v : Bool} (h : w[j]?=some v) (l : answer a b=false) :
    let k := 2*j+1
    let t := readTime a b w k
    diagnostic a b w k t (site a b w k t)=(!v) := by
  obtain ⟨_,f,g⟩ := physical a b w h l
  have e := (trail a b w (2*j+1) _ (Nat.le_of_lt f)).1
  change diagnostic a b w _ _ _≠value a b w (2*j+1) (readTime a b w (2*j+1)) at e
  rw [g] at e
  exact Bool.eq_not_of_ne e

end Rule30.QueueVeto.Ridge
