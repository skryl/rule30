import Rule30.WatchHeadCanalChimeLeadIdle
import Rule30.WatchHeadCanalReturnSignal

/-! The farthest stations need not be present at time zero.
An arbitrary number of them can start completely blank, take on
the exact periodic medium by a prescribed date, and carry the
return packet from the real Chime write. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead.Extension
open Watched.Control.Seven.Edge.Sound

variable (t : Nat) (a : Bool)

/-- At time u a guaranteed interval of the periodic field ends at
station u+5. This is a bound on the prepared pattern. No information
is being sent east at 41 sites per tick. -/
theorem growing (u : Nat) (l : u≤t) :
    Lower (run (assembled t a) u) (site (u+5)) 8 := by
  have h := rear t a
  rw [show run (assembled t a) t=run (run (assembled t a) u) (t-u) by
    rw [←run_add,Nat.add_sub_cancel' l]] at h
  have g := Latch.west h
  rw [show Latch.origin t 0-41*↑(t-u:Nat)=site (u+5) by
    unfold Latch.origin Latch.distance site;omega] at g
  exact g

theorem present (u j : Nat) (l : u≤t) (e : j≤u+5) :
    Lower (run (assembled t a) u) (site j) (8+(u+5-j)) := by
  have h := Fork.westward (growing t a u l) (u+5-j)
  rwa [show site (u+5)-41*↑(u+5-j:Nat)=site j by unfold site;omega] at h

theorem installed : Lower (run (assembled t a) t) (edge t) 0 := by
  rw [arrival,endRow]
  exact lower _ _ _

theorem vacant (m : Nat) (v : 41*m+41<t) :
    ∀i≥edge t-41*↑m,assembled t a i=false := by
  intro i l
  exact right t a 0 (by omega) i (by unfold wire;omega)


theorem stations (m : Nat) (v : 41*m+41<t) (j : Nat) (l : j<m) :
    let b := edge t-41*↑j
    (∀ i : Nat,i<41 → assembled t a (b-↑i)=false) ∧
    Lower (run (assembled t a) t) b j ∧
    ∃ i : Nat,i<41 ∧ run (assembled t a) t (b-↑i)=true := by
  have g : Lower (run (assembled t a) t) (edge t-41*↑j) j := by
    have z := Fork.westward (installed t a) j
    rwa [Nat.zero_add] at z
  refine ⟨fun i p => vacant t a m v _ (by omega),g,?_⟩
  have w : ∀ u : Fin 13,¬∀i : Fin 6,ground u.val i.val=false := by decide +kernel
  apply Classical.byContradiction
  intro e
  apply w ⟨j%13,by omega⟩
  intro i
  apply Bool.eq_false_iff.mpr
  intro p
  apply e
  refine ⟨i.val,by omega,?_⟩
  rw [g]
  simpa only [ground,Canal.field,Nat.mod_mod] using p

theorem packetAt (j : Nat) :
    Pulse (run (assembled t true) (t+1168+129*j)) (edge t-41*↑j) := by
  rw [run_add,run_add,arrival]
  exact ((packet (depth t)).2.arrival j).2

theorem generated :
    pins (depth t) (run (assembled t true) (t+170))=key := by
  rw [run_add,arrival]
  exact written _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead.Extension
