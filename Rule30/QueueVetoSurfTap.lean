import Rule30.QueueVetoSurfResult

/-! Toggle exactly one write-side site after sampling. The rank
now returns the opposite value at the original read appointment.
All other global ranks with lower indices are unaffected. -/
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

def altered (a b : Bool) (w : Word) (j : Nat) : Row := fun x =>
  let r := run (row a b w) (1+writeTime w)
  if x=location a b w j (writeTime w) then !(r x) else r x

def changed (a b : Bool) (w : Word) (j t : Nat) :=
  run (altered a b w j) (t-writeTime w)

variable (a b : Bool) (w : Word)

theorem trail (j t : Nat) (h : writeTime w≤t) :
    Rightmost (changed a b w j t) (run (row a b w) (1+t)) (location a b w j t) := by
  have e : Rightmost (altered a b w j) (run (row a b w) (1+writeTime w))
      (location a b w j (writeTime w)) := by
    constructor
    · simp [altered]
    intro x g
    exact if_neg (by omega)
  have g := e.after (t-writeTime w)
  rw [←run_add,Nat.add_assoc,Nat.add_sub_of_le h,location,
    show axis a b w j+↑(1+writeTime w:Nat)+↑(t-writeTime w:Nat)=location a b w j t by
      unfold location;omega] at g
  exact g

theorem ordered {k n : Nat} (s : k<n) : upper a b w n<upper a b w k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : upper a b w (n+1)<upper a b w n := (clock a b w).decrease n
    by_cases z : k=n
    · rwa [z]
    exact Int.lt_trans h (ih (by omega))

theorem earlier {k j t : Nat} (f : 3≤k) (s : k<slot j) (l : writeTime w≤t) :
    changed a b w j t (rank a b w k+↑(1+t:Nat))=scene a b w t k := by
  have h := ordered a b w s
  apply (trail a b w j t l).2
  unfold location axis rank
  rw [if_neg (by omega),if_neg (by omega)]
  omega

theorem reversal {j : Nat} {v : Bool} (h : w[j]?=some v) (l : answer a b=false) :
    let k := rawIndex j
    let t := readTime a b w k
    changed a b w k t (location a b w k t)=(!v) := by
  obtain ⟨_,_,_,f,g⟩ := stored a b w h l
  have e := (trail a b w (rawIndex j) (readTime a b w (rawIndex j)) (Nat.le_trans (Nat.le_add_right ..) f)).1
  change changed a b w _ _ _≠value a b w _ _ at e
  rw [g] at e
  exact Bool.eq_not_of_ne e

end Rule30.QueueVeto.Surf
