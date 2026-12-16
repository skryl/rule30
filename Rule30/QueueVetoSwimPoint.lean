import Rule30.QueueVetoSwimBook

/-! The edit follows the write observation at logical writeTime.
The entire compact walk up to command four, including every mask
for the payload, is therefore unchanged. -/
namespace Rule30.QueueVeto.Swim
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
open Surf

def view (a b : Bool) (w : Word) (j : Nat) : View := fun t k =>
  if t≤writeTime w then scene a b w t k
  else changed a b w j t (rank a b w k+↑(1+t:Nat))

def record (a b : Bool) (w : Word) (j : Nat) :=
  Needle.walk (program a b w) (view a b w j) 1

def head (a b : Bool) (w : Word) (j k : Nat) :=
  Needle.head (view a b w j) k (record a b w j k)

variable (a b : Bool) (w : Word) (j : Nat)

theorem before {t : Nat} (e : t≤writeTime w) : view a b w j t=scene a b w t := by
  funext k
  rw [view,if_pos e]

theorem after {k : Nat} (g : 3≤k) (l : k<slot j) (t : Nat) :
    view a b w j t k=scene a b w t k := by
  rw [view]
  split
  · rfl
  exact earlier a b w g l (by omega)

theorem target {t : Nat} (e : writeTime w<t) :
    view a b w j t (slot j)=(!scene a b w t (slot j)) := by
  rw [view,if_neg (by omega)]
  exact Bool.eq_not_of_ne (trail a b w j t (Nat.le_of_lt e)).1

theorem writeStamp (k : Nat) :
    (stamp a b w (k+1)).extent=(stamp a b w k).extent+
      (Needle.write (program a b w) (scene a b w) k (stamp a b w k)).length := rfl

theorem untilWrite (h : answer a b=false) (k : Nat) (l : k≤3) :
    (stamp a b w k).date<Needle.due k (stamp a b w (k+1)).extent ∧
      Needle.due k (stamp a b w (k+1)).extent≤writeTime w := by
  have f := Surf.order a b w k (live a b w h k)
  refine ⟨f.1,?_⟩
  by_cases e : k=3
  · rw [e,show 3+1=4 by decide,Surf.length _ _ _ h]
    exact Nat.le_refl _
  have u := increasing a b w h (k:=k+1) (m:=3) (by omega)
  have g := (Surf.order a b w 3 (live a b w h 3)).1
  change (stamp a b w 3).date<Needle.due 3 (stamp a b w 4).extent at g
  rw [Surf.length _ _ _ h] at g
  exact Nat.le_trans (Nat.le_of_lt f.2) (Nat.le_trans u (Nat.le_of_lt g))

theorem unchanged (h : answer a b=false) (k : Nat) (l : k≤4) :
    record a b w j k=stamp a b w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨f,g⟩ := untilWrite a b w h k (by omega)
    have t := Nat.le_trans (Nat.le_of_lt f) g
    rw [writeStamp] at g
    change Needle.advance (program a b w) (view a b w j) k (record a b w j k)=
      Needle.advance (program a b w) (scene a b w) k (stamp a b w k)
    rw [ih (by omega)]
    have z : Needle.write (program a b w) (view a b w j) k (stamp a b w k)=
        Needle.write (program a b w) (scene a b w) k (stamp a b w k) := by
      rw [Needle.write,Needle.head,before _ _ _ _ t];rfl
    rw [Needle.advance,Needle.advance,z]
    rw [before _ _ _ _ g]

theorem initialHeads (h : answer a b=false) (k : Nat) (l : k<4) :
    head a b w j k=(tape a b w k).head?.getD false := by
  obtain ⟨f,g⟩ := untilWrite a b w h k (by omega)
  have t := Nat.le_trans (Nat.le_of_lt f) g
  rw [head,unchanged _ _ _ _ h _ (by omega),Needle.head,before _ _ _ _ t]
  exact heads a b w k (live _ _ _ h _)

end Rule30.QueueVeto.Swim
