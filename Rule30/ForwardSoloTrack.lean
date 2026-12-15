import Rule30.ForwardSoloClock

/-!
The tracked scene at a return to the source is the current pair
on rays −3 and −2. The origin walker has value zero at that point.
Every additional left move in a real command adds eight to it.
-/
namespace Rule30.ForwardSolo
open Rotor.Front.Pair.Compass
open Queue (panel data code launch)
open Queue.Echo (rows)
open CTS (Program)
open Pulse (Word)
open ForwardTandem (Film)
open ForwardBounce (Search Desk Read Survey Follows)
open ForwardLocal (Live Fast now travel ahead)
open ForwardScout (Transfer probe)

def reset (L : Film) (t : Nat) : Desk :=
  ⟨t,ForwardDelay.view (L t) 0 (-2),0⟩

structure System (L : Film) (O d : Nat) (H : Search) (R : Desk → Prop) : Prop where
  fast : Fast O d R
  back : Transfer R H (ForwardLocal.probe d)
  follows : Follows O d H R
  restart : ∀ t, 0<O+t → R (reset L t)

variable {L : Film} {O d : Nat} {H : Search} {R : Desk → Prop} {a b : Desk}
  {v : Option Bool}

theorem installed (p : Program) (w : Word) :
    let d := (data p).length
    let x := (code p).row w
    let L := rows d x
    let O := launch 0 w
    System L O d (probe L d) (Live p L O) := by
  let d := (data p).length
  let x := (code p).row w
  let L := rows d x
  let O := launch 0 w
  have q (k : Nat) : L k=(panel p).stream (O+k) := by
    unfold L O x d
    rw [rows,Queue.encoded]
    exact (panel p).clock (launch 0 w) k
  have k := ForwardScout.fits q
  obtain ⟨f,_⟩ := ForwardLocal.equipped p w
  refine ⟨f,k.back,⟨ForwardScout.unique,?_,f.move⟩,?_⟩
  · intro a j h g
    obtain ⟨b,u,i,e⟩ := f.obtainNext h g
    exact ⟨b,(k.eq h).mpr u,i,e⟩
  intro t e
  obtain ⟨r,u⟩ := ForwardTandem.present p _ e
  rw [←q] at u
  refine ⟨r,⟨e,?_,u⟩,Nat.zero_le _,?_⟩
  · intro n
    change L (t+n)=(panel p).stream (O+t+n)
    rw [q,Nat.add_assoc]
  simp [reset,ForwardPulse.rail]

theorem elapsed (f : Read (ForwardLocal.probe d) a v b) :
    a.lag≤b.lag ∧ now d a<now d b := by
  cases f with
  | one u => exact ⟨(travel u).1,ahead u⟩
  | zero u i | empty u i =>
    exact ⟨Nat.le_trans (travel u).1 (travel i).1,Nat.lt_trans (ahead u) (ahead i)⟩

theorem positive (g : Survey (ForwardLocal.probe d) a b) : now d a<now d b := by
  induction g with
  | last h => exact (elapsed h).2
  | step h _ ih => exact Nat.lt_trans (elapsed h).2 ih

end Rule30.ForwardSolo
