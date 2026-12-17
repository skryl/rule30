import Rule30.BobbinOrbitHome
import Rule30.Front

/-!
A physical contact is reloaded from the previously admitted bit.
Its two settings distinguish X from 01001. In the growing branch
the third bit of Z is needed four ticks later at the middle of the
contiguous Y written by that sweep.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word line)
open HiddenTile.Holly
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 300000

def contactRow (k : Nat) := run (row false) (stamp (3*k))
def branchRow (k : Nat) (b : Bool) := Hub.replace (contactRow k) 2571 b
def register (k : Nat) := run (row false) (stamp k+301)
def muted (k : Nat) := Hub.replace (register k) 2424 false

theorem held (k : Nat) :
    Station.Ready (orbit Tag.base (3*k)) repeatN 0 0 := by
  have h := Tag.baseReady.after (3*k)
  rw [(Station.cycle 0 k).1,Station.Ready] at h
  have e (j : Nat) : deck repeatN j=deck repeatN 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have p : Repeats repeatN j 1 := ⟨by decide,fun _ _ => rfl⟩
      rw [p.same,ih]
  rw [e] at h
  exact h

theorem pinLow (k : Nat) : contactRow k 2571=false := by
  rw [contactRow,shift]
  exact (held k).circulates 0 |>.2.2.2.1

theorem reloaded (k : Nat) :
    contactRow (k+2) 2571=admit Tag.base false (3*k+2) := by
  rw [contactRow,shift,orbit,←run_add]
  change pin Tag.base (3*(k+2))=_
  rw [Tag.baseReady.contact _ (.inl (Tag.baseReady.circulates (k+2)).1),
    show 3*(k+2)=3*k+2+4 by omega]
  exact Tag.baseReady.readback _

theorem route (k : Nat) (b : Bool) :
    branchRow k b=Tag.beginAt (orbit Tag.base (3*k)) (!b) := by
  have e : run (orbit Tag.base (3*k)) 64012=contactRow k := (shift _).symm
  unfold Tag.beginAt
  cases b
  · rw [if_pos (by decide),e]
    funext i
    rw [branchRow,Hub.replace]
    split
    · rename_i h
      rw [h,pinLow]
    rfl
  rw [if_neg (by decide),patch,e,pinLow]
  rfl

theorem unchanged (k : Nat) : branchRow k false=contactRow k := by
  funext i
  rw [branchRow,Hub.replace]
  split
  · rename_i h
    rw [h,pinLow]
  rfl

theorem toggled (k : Nat) (i : Int) : branchRow k true i≠contactRow k i ↔ i=2571 := by
  rw [branchRow,Hub.replace]
  split
  · rename_i h
    rw [h,pinLow]
    decide
  simp_all

private theorem revised {x y : Row} (h : Round x 0 false y) :
    run (patch x) 1404 1918=true := by
  have a := Ring.youngest (Ring.switched (op:=false) (i:=items 0)
    (y:=back false y) h.ring)
  have e : HiddenTile.Holly.Home.Four.switch (mount x)=view (patch x) 2550 := by
    funext j
    simp only [HiddenTile.Holly.Home.Four.switch,patch,mount,view,Hub.replace,
      show (2550:Int)+21=2571 by decide,show (2550:Int)+j=2571 ↔ j=21 by omega]
  rw [e] at a
  unfold Ring.atD Recurrent.frame at a
  rw [HiddenTile.Fir.view_run,view] at a
  change (!run (patch x) 1404 1918)=false at a
  simpa using a

theorem response (k : Nat) (b : Bool) :
    glyph (run (branchRow k b) 301)=switch b ∧
    run (branchRow k b) 1404 1918=b ∧
    ∀ t, detector.fires (run (branchRow k b) t) ↔ b=true ∧ ∃r,t=76027+period*r := by
  rw [route]
  have h := held k
  cases b
  · have v := (display h.round).1
    have a := h.round.newest
    change (!run (orbit Tag.base (3*k)) 65416 1918)=true at a
    rw [show 65416=64012+1404 by decide,run_add] at a
    exact ⟨v,by simpa using a,fun t =>
      iff_of_false (Tag.live h t).2.2 (by simp)⟩
  have v := (alternate h.round).1
  refine ⟨v,?_,fun t => ?_⟩
  · exact revised h.round
  rw [and_iff_right rfl]
  exact (Tag.halted h t).2

theorem growing (k : Nat) :
    read (row false) (3*k)=X ∧ read (row false) (3*k+1)=P ∧
    read (row false) (3*k+2)=Z ∧ issue (row false) (3*k+2)=Y := by
  refine ⟨(returning _).1.trans ?_,(returning _).1.trans ?_,(returning _).1.trans ?_,
    (returning _).2.mpr (by omega)⟩
  all_goals unfold letter; split <;> first | rfl | omega | split <;> first | rfl | omega

theorem made (k : Nat) :
    register (3*k+2) 2424=true ∧ printout (run (register (3*k+2)) 4)=Y ∧
    run (muted (3*k+2)) 4 2428=false := by
  have a : glyph (register (3*k+2))=Z := (growing k).2.2.1
  have e : printout (run (register (3*k+2)) 4)=Y := by
    rw [register,←run_add]
    exact (growing k).2.2.2
  simp only [glyph,Z,List.cons.injEq] at a
  have u := a.2.2.1
  refine ⟨u,e,?_⟩
  have d : Rightmost (register (3*k+2)) (muted (3*k+2)) 2424 := by
    refine ⟨by rw [muted,Hub.replace,if_pos rfl,u];decide,?_⟩
    intro j gt
    rw [muted,Hub.replace,if_neg (by omega)]
  have v : run (register (3*k+2)) 4 2428≠run (muted (3*k+2)) 4 2428 := (d.after 4).1
  simp only [printout,Y,List.cons.injEq] at e
  rw [e.2.2.1] at v
  simpa using v

end Rule30.ForwardLoom.Bobbin.Orbit
