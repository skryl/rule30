import Rule30.QueueVetoSurfClock

/-! Every head and mask used by the compact parser is an
actual physical reading. Its entire walk agrees with the
mathematical extension used to prove the rank recurrence. -/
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

def issue (a b : Bool) (w : Word) (k : Nat) :=
  Needle.write (program a b w) (aux a b w) k (refStamp a b w k)

def gap (a b : Bool) (w : Word) (k : Nat) :=
  Needle.due k ((refStamp a b w k).extent+(issue a b w k).length)

variable (a b : Bool) (w : Word)

theorem start : issue a b w 0=[a,b] := by
  rw [issue,Needle.write,Needle.head,show refStamp a b w 0=⟨1,0⟩ from rfl]
  dsimp only
  rw [show aux a b w 0 0=true from boot a b w 0]
  rfl

theorem extentBound (k : Nat) : 3≤(refStamp a b w (k+1)).extent := by
  induction k with
  | zero =>
    rw [show refStamp a b w 1=Swell.stamp a b 1 from visits a b w 1,
      (Swell.visits a b).1]
    exact Nat.le_refl _
  | succ k ih =>
    change 3≤(refStamp a b w (k+1)).extent+(issue a b w (k+1)).length
    exact Nat.le_trans ih (Nat.le_add_right ..)

theorem headAt (k : Nat) :
    scene a b w (refStamp a b w k).date k=aux a b w (refStamp a b w k).date k := by
  by_cases l : k<3
  · apply early
    rw [show refStamp a b w k=Swell.stamp a b k from visits a b w ⟨k,l⟩]
    rcases k with _|_|_|k
    · exact (by decide : 0≤64)
    · rw [(Swell.visits a b).1];decide
    · rw [(Swell.visits a b).2];cases a <;> decide
    omega
  exact large _ _ _ (by omega) _

theorem maskAt (k i : Nat) (h : (refStamp a b w k).extent≤i) :
    scene a b w (gap a b w k) i=aux a b w (gap a b w k) i := by
  cases k with
  | zero =>
    apply early
    rw [gap,start]
    exact (by decide : 8≤64)
  | succ k => exact large _ _ _ (Nat.le_trans (extentBound a b w k) h) _

theorem alignedWalk (k : Nat) : stamp a b w k=refStamp a b w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Needle.advance (program a b w) (scene a b w) k (stamp a b w k)=
      Needle.advance (program a b w) (aux a b w) k (refStamp a b w k)
    rw [ih]
    have u : Needle.write (program a b w) (scene a b w) k (refStamp a b w k)=
        issue a b w k := by rw [Needle.write,Needle.head,headAt];rfl
    rw [Needle.advance,Needle.advance,u]
    have g := Needle.pack_eq (M:=scene a b w (gap a b w k))
      (N:=aux a b w (gap a b w k)) (refStamp a b w k).extent (issue a b w k)
      (fun i h _ => maskAt a b w k i h)
    unfold gap at g
    rw [g]
    rfl

theorem appointment (k : Nat) (l : ∀v<k,tape a b w v≠[]) :
    stamp a b w k=Needle.book (scene a b w 0) k (tape a b w k) := by
  have h : scene a b w 0=aux a b w 0 := funext (early a b w (by decide))
  rw [alignedWalk,h,reference a b w k l]

theorem heads (k : Nat) (h : tape a b w k≠[]) :
    run (row a b w) (1+(stamp a b w k).date) (rank a b w k+↑(1+(stamp a b w k).date:Nat))=
      (tape a b w k).head?.getD false := by
  rw [←physical,alignedWalk,headAt]
  exact Needle.physical (loaded a b w) (counts a b w _) h

theorem writes (k : Nat) (h : tape a b w k≠[]) :
    Needle.write (program a b w) (scene a b w) k (stamp a b w k)=
      Veil.issue (program a b w) k ((tape a b w k).head?.getD false) := by
  rw [Needle.write,Needle.head,physical]
  exact congrArg (Veil.issue (program a b w) k) (heads a b w k h)

theorem order (k : Nat) (h : tape a b w k≠[]) :
    let g := Needle.due k (stamp a b w (k+1)).extent
    (stamp a b w k).date<g ∧ g<(stamp a b w (k+1)).date := by
  rw [alignedWalk,alignedWalk]
  exact Needle.order (loaded a b w) (counts a b w _) h

theorem firstVisits :
    stamp a b w 1=⟨3,16⟩ ∧ stamp a b w 2=⟨if a then 4 else 3,due a⟩ := by
  rw [alignedWalk,alignedWalk,show refStamp a b w 1=Swell.stamp a b 1 from visits a b w 1,
    show refStamp a b w 2=Swell.stamp a b 2 from visits a b w 2]
  exact Swell.visits a b

end Rule30.QueueVeto.Surf
