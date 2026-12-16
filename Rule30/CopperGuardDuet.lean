import Rule30.CopperGuardForkSocket
import Rule30.DuetDirect
/-!
Convert either value of the first Duet result into a moving front.
The conversion takes four ordinary ticks. It accepts either value
of the second register, arbitrary high data, and an independent
western continuation up to two clear cells.
-/
namespace Rule30.Copper.GuardDuet
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Watched.Control (build)
open Watched.Control.Motion (start journey result)
open Watched.Control.Motion.Duet (Map State second compute Holds word literal)
open Watched.Control.Motion.Duet renaming first → primary
open Watched.Control.Motion.Duet.Sync (ticks prepare prep started)
set_option maxRecDepth 8192

def base (c : Row) := stitch (fun _ => true) (fun i => c (i+2)) (-4) 4
def rail (c : Row) (i : Nat) := base c (-↑i)
def out (c : Row) (x : Nat) : Row := fun i => frame (build (rail c) x) 4 (i-2)

variable (c : Row) {x : Nat} {j : State}

theorem front (h : Holds x j) (i : Int) (l : i≤3) :
    build (rail c) x i=base c i := by
  rw [build]
  split
  · rw [rail,show -↑(-i).toNat=i by omega]
  have high : ∀ s : State, ∀ k : Fin 3, (word s).testBit k.val=true := by decide
  rw [Watched.Match.same (n:=42) h _ (by omega),base,upper _ _ _ _ _ (by omega)]
  exact high j ⟨(i-1).toNat,by omega⟩

theorem nearby (h : Holds x j) (i : Int) (l : -2≤i) (u : i≤2) :
    out c x i=frame (build (fun _ => true) (word j)) 4 (i-2) := by
  apply light_cone
  intro k a b
  rw [build,build]
  split
  · rw [rail,base,upper _ _ _ _ _ (by omega)]
  exact Watched.Match.same (n:=42) h _ (by omega)

theorem code (h : Holds x j) :
    out c x (-2)=false ∧ out c x (-1)=false ∧ out c x 0=(!primary j) ∧
    out c x 1=(!primary j) ∧ out c x 2=primary j := by
  rw [nearby _ h (-2) (by decide) (by decide), nearby _ h (-1) (by decide) (by decide),
      nearby _ h 0 (by decide) (by decide), nearby _ h 1 (by decide) (by decide),
      nearby _ h 2 (by decide) (by decide)]
  clear h
  revert j
  decide +kernel

theorem west (h : Holds x j) (m : c (-2)=false) (n : c (-1)=false)
    (i : Int) (l : i<0) : out c x i=c i := by
  rcases (show i= -2 ∨ i= -1 ∨ i< -2 by omega) with rfl|rfl|z
  · exact (code c h).1.trans m.symm
  · exact (code c h).2.1.trans n.symm
  have b : frame (base c) 4 (i-2)=c i := by
    rw [base,lower _ _ _ _ _ (by omega),Int.sub_add_cancel]
  exact Eq.trans (light_cone (fun k _ r => front c h _ (by omega))) b

end Rule30.Copper.GuardDuet
