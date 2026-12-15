import Rule30.HiddenTileIvyBudInstall

/-! Locations on the original orbit. Both physical raw contacts
stay fixed when the storage duration changes. -/
namespace Rule30.HiddenTile.Ivy.Bud
open Willow (Slot encode older newer)
open Twig (Raw Strike)
open Fir (view)

def panel (r : Nat → Row) (n k : Nat) := view (r (length n*k+15977)) 1611
def record (r : Nat → Row) (n k u : Nat) :=
  view (r (length n*k+moment n u)) (16856+position n u)
def aperture (x : Row) (n k : Nat) := panel (run x) n k
def child (x : Row) (n k : Nat) := run x (length n*k+16075) 1733
def occupied (x : Row) (n k : Nat) := Cedar.occupied (aperture x n k)
def launch (x : Row) (n k : Nat) := run x (length n*k+15977) 1640
def bit (r : Nat → Row) (n k u : Nat) :=
  r (length n*k+moment n (u+1)) (16856+position n (u+1)+10)

variable {x y : Row} {i a : Slot} {n k u : Nat}

theorem aperture.actual (x : Row) (n k : Nat) :
    Twig.read (orbit (machine x) n k)=aperture x n k := by
  funext j
  rw [Twig.read.actual,orbit,←run_add,machine,Fir.view_run,aperture,panel,view,view,view]
  congr 1;omega

theorem record.actual (x : Row) (n k u : Nat) :
    checkpoint (run (orbit (machine x) n k)) n u=record (run x) n k u := by
  funext j
  rw [checkpoint,orbit,←run_add,machine,Fir.view_run,view,view,record,view]
  congr 1;omega

theorem Ready.raw (g : Ready x n i) (k : Nat) :
    Raw (aperture x n k) (older (state i k)) := by
  rw [←aperture.actual]
  exact (Running.atTurn g k).raw

theorem Ready.occupied (g : Ready x n i) (k : Nat) :
    Bud.occupied x n k ↔ older (state i k)=true := (g.raw k).2.2.2.2

theorem Ready.writer (g : Ready x n i) (k : Nat) :
    launch x n k=older (state i k) := (g.raw k).2.2.1

theorem Ready.child (g : Ready x n i) (k : Nat) :
    Bud.child x n k=older (state i k) := by
  have e := (g.raw k).2.2.2.1
  rw [aperture,panel,Cedar.result,Fir.view_run,←run_add,view,Nat.add_assoc] at e
  exact e

theorem Ready.reset (g : Ready x n i) (k : Nat) :
    Residue (record (run x) n k 0) (stages (n+1) (supply n)) (product (state i k)) := by
  rw [←record.actual]
  exact (Running.atTurn g k).travel.start

theorem Ready.memory (g : Ready x n i) (k : Nat) (l : u≤n) :
    Dormant (record (run x) n k (u+1)) (stages (n-u) (supply n)) (product (state i k)) := by
  rw [←record.actual]
  exact (Running.atTurn g k).travel.stored l

theorem Ready.feedback (g : Ready x n i) (k : Nat) (l : u≤n) :
    bit (run x) n k u=(Bud.child x n k && newer (state i k)) ∧
    launch x n (k+1)=bit (run x) n k u ∧
    Raw (aperture x n (k+1)) (bit (run x) n k u) := by
  have e : bit (run x) n k u=product (state i k) := (g.memory k l).hidden
  rw [e,g.child,g.writer,state.succ,next,recovered,Willow.pair.left]
  have h := g.raw (k+1)
  rw [state.succ,next,recovered,Willow.pair.left] at h
  exact ⟨rfl,rfl,h⟩

theorem Ready.pair (g : Ready x n i) (k : Nat) :
    run x (length n*(k+1)) 16860=product i ∧
    run x (length n*(k+1)) 16863=product i := by
  have e := Willow.cells (Running.returned g k)
  rw [orbit,machine,Fir.view_run,next,recovered,Willow.pair.left,Willow.pair.right] at e
  exact e

end Rule30.HiddenTile.Ivy.Bud
