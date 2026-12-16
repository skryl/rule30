import Rule30.QueueVetoSurfWalk

/-! On the live run the arbitrary encoded word is appended at
command three. Every bit supplies the physical write-side mask
and is sampled again, later on the same ray, as a queue head. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def slot (j : Nat) := 6+j
def writeTime (w : Word) := Needle.due 3 (extent w)
def readTime (a b : Bool) (w : Word) (j : Nat) := (stamp a b w (slot j)).date
def axis (a b : Bool) (w : Word) (j : Nat) := rank a b w (slot j)
def location (a b : Bool) (w : Word) (j t : Nat) :=
  axis a b w j+↑(1+t:Nat)
def value (a b : Bool) (w : Word) (j t : Nat) :=
  run (row a b w) (1+t) (location a b w j t)

variable (a b : Bool) (w : Word) {j : Nat} {v : Bool}

theorem third (h : answer a b=false) : tape a b w 3=[true] :=
  by cases a <;> cases b <;> first | rfl | contradiction

theorem fourth (h : answer a b=false) : tape a b w 4=app w :=
  Veil.update (program a b w) [true] 3 true [] (third a b w h)

theorem emitted (h : answer a b=false) :
    Needle.write (program a b w) (scene a b w) 3 (stamp a b w 3)=app w := by
  rw [writes _ _ _ _ (live a b w h _),third _ _ _ h]
  rfl

theorem length (h : answer a b=false) : (stamp a b w 4).extent=extent w := by
  rw [appointment _ _ _ _ (fun i _ => live a b w h i),Needle.book,fourth _ _ _ h]
  dsimp only
  rw [extent,app,List.length_cons,List.length_cons]
  omega

theorem stated (z : (body w)[j]?=some v) : slot j<extent w := by
  have l := (List.getElem?_eq_some_iff.mp z).choose
  unfold slot extent
  omega

theorem chosen (z : (body w)[j]?=some v) :
    axis a b w j=(install w).rank (slot j)+shift w ∧ 440≤axis a b w j := by
  have g := Nat.le_of_lt (stated w z)
  have q := (install w).earlier g
  unfold axis rank
  rw [if_neg (by unfold slot;omega),located _ _ _ g]
  unfold shift
  omega

theorem present (z : (body w)[j]?=some v) : value a b w j 0=v := by
  change Ruler.frame (row a b w) 1 (rank a b w (slot j))=v
  rw [rank,if_neg (by unfold slot;omega),aligned _ _ _ (Nat.le_of_lt (stated w z))]
  exact loadedBody z

theorem queued (z : (body w)[j]?=some v) (h : answer a b=false) :
    (tape a b w (slot j)).head?=some v := by
  have g : j<(body w).length := (List.getElem?_eq_some_iff.mp z).choose
  have d : 2+j<(app w).length := by rw [app,List.length_cons,List.length_cons];omega
  have f := Veil.back (program a b w) [true] 3 true [] (third a b w h) _ d
  have e : (app w)[2+j]=v := by
    have v' : (app w)[2+j]?=some v := by
      rw [app,show 2+j=j+1+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ,z]
    rw [List.getElem?_eq_getElem d] at v'
    exact Option.some.inj v'
  rw [slot,show 6+j=3+[true].length+(2+j) by simp;omega]
  exact f.trans (congrArg some e)

theorem mask (z : (body w)[j]?=some v) : value a b w j (writeTime w)=v := by
  have l := stated w z
  have d : 2^(slot j+1) ∣ writeTime w := by
    unfold writeTime Needle.due
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 l) _
  change scene a b w (writeTime w) (slot j)=v
  rw [large _ _ _ (by unfold slot;omega), (counts a b w _ _ l _ d).1,
    ←large _ _ _ (by unfold slot;omega)]
  exact present a b w z

theorem read (z : (body w)[j]?=some v) (h : answer a b=false) :
    value a b w j (readTime a b w j)=v := by
  have e := heads a b w (slot j) (live _ _ _ h _)
  rw [queued a b w z h] at e
  exact e

theorem increasing (h : answer a b=false) {k m : Nat} (g : k≤m) :
    (stamp a b w k).date≤(stamp a b w m).date := by
  induction g with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have z := order a b w m (live a b w h m)
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_trans z.1 z.2))

theorem margin (h : answer a b=false) (j : Nat) :
    writeTime w+2^(8+4*w.length)≤readTime a b w j := by
  have v := increasing a b w h (k:=4) (m:=slot j) (by unfold slot;omega)
  have d : (stamp a b w 4).extent=extent w := length a b w h
  have g : 2*4*2^(stamp a b w 4).extent≤(stamp a b w 4).date := by
    rw [appointment _ _ _ _ (fun i _ => live a b w h i),Needle.book]
    exact Nat.le_add_right ..
  rw [d] at g
  unfold writeTime Needle.due
  rw [show 8+4*w.length=extent w by rw [extent,bodyLength];omega]
  unfold readTime
  omega

end Rule30.QueueVeto.Surf
