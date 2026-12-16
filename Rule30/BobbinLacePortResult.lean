import Rule30.BobbinLacePortRead

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! Common periodic exteriors and a time-independent observer. -/
variable (u : Pairs) (z : Nat)

def west (u : Pairs) := Duet.leftSize (ticks (full u).length) []
def east (u : Pairs) (z : Nat) : Int :=
  ↑(Duet.Sync.position (full u).length)+1+↑(Duet.literal 0 z).log2

theorem wall (j : Nat) (g : west u≤j) : board u z (-↑j)=Watched.Control.ground 0 j :=
  Duet.Sync.left _ _ _ j [] g

theorem periodic (j : Nat) (g : west u≤j) :
    board u z (-↑(j+155:Nat))=board u z (-↑j) := by
  rw [wall u z _ (by omega),wall u z j g]
  unfold Watched.Control.ground Watched.Control.field
  rw [Watched.Control.periodic]

theorem blank (j : Int) (g : east u z<j) : board u z j=false :=
  Duet.Sync.right _ _ _ j [] g

theorem detector :
    (∃ t,run (board u z) t 0=false ∧ run (board u z) t 1=true) ↔
    Halts CTS.next CTS.halted (CTS.initial source (start u)) := by
  simp only [←Watched.alarm_iff]
  exact result u z

theorem afterEmpty (k : Nat) (h : line source (start u) k=[])
    (m : ∀ j<k,line source (start u) j≠[]) :
    First (board u z) (heardAt k) ∧ ticks (k+1)<heardAt k := by
  obtain ⟨a,b⟩ := (haltedAt u k).mp h
  have e : k=last u := by
    apply Classical.byContradiction
    intro ne
    exact m _ (show last u<k by omega) ((haltedAt _ _).mpr ⟨a,Nat.le_refl _⟩)
  rw [e]
  exact ⟨active u z a,by unfold heardAt deadline;omega⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
