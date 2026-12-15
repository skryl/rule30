import Rule30.HiddenTileHollySerialDetect
import Rule30.RoutingSync

/-! Five synchronizing triples on the period-101 stock.
They bound the entire initial patch linearly in its duration.
The phase immediately outside the patch is independent of length. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)
open Routing.Sync (Mark slide undo)

def base (d : Nat) := view (stock 0) (1879-10*↑d)
def offset (t : Nat) : Int :=
  if t%5=0 then 0 else if t%5=1 then 5 else if t%5=2 then 17 else if t%5=3 then 42 else 46
def left (d : Nat) : Int := -963+10*↑d-101*↑(d/5:Nat)
def edge (d t : Nat) := left d+51*↑(t/5:Nat)+offset t

theorem wave (d t : Nat) (j : Int) :
    run (base d) t j=bit (1974-10*↑d+j+10*↑t) := by
  have a := congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase 0 t) (1879-10*↑d+j-↑t)
  rw [Ruler.frame,Int.sub_add_cancel,stock,Nat.zero_add] at a
  rw [base,Fir.view_run,view,a]
  exact bit.same (by omega)

theorem starts (d : Nat) : edge d 0=left d := by simp [edge,offset]
theorem bound (d : Nat) : edge d d≤ -819 := by
  unfold edge left offset
  split <;> omega
theorem step (d t : Nat) : edge d t+4≤edge d (t+1) := by
  unfold edge offset
  split <;> split <;> omega

theorem phase (d t : Nat) (r : Int) :
    slide (run (base d) t) 1 (edge d t+r)=
      bit (12+offset t+10*↑(t%5:Nat)+r) := by
  rw [slide,←run_add,wave]
  apply bit.same
  unfold edge left
  omega

theorem markAt (d t : Nat) : Mark (slide (run (base d) t) 1) (edge d t) := by
  have z := phase d t 0
  rw [Int.add_zero,Int.add_zero] at z
  rw [Mark,z,phase,phase]
  rcases (show t%5=0 ∨ t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 by omega) with h|h|h|h|h <;>
    unfold offset <;> rw [h] <;> decide

variable {x : Row} {d : Nat} {ms : Codebook} {i : Value}

theorem rewind (g : ∀j,j< -819 → run x d j=stock 99 (j+790)) :
    ∀j,j<left d → x j=base d j := by
  have z (m t : Nat) (l : t+m=d) : ∀j,j<edge d t → run x t j=run (base d) t j := by
    induction m generalizing t with
    | zero =>
      rw [Nat.add_zero] at l
      subst t
      intro j h
      have b := bound d
      rw [g _ (by omega),wave,stock]
      exact bit.same (by omega)
    | succ m ih =>
      have next := ih (t+1) (by omega)
      have s := step d t
      have e (j : Int) (l : j<edge d t+3) :
          slide (run x t) 1 j=slide (run (base d) t) 1 j := by
        rw [slide,slide,←run_add,←run_add]
        exact next _ (by omega)
      have a : Routing.Sync.Strip (slide (run (base d) t) 1)
          (slide (run x t) 1) (slide (run (base d) t) 1) (edge d t) (edge d t+3) :=
        ⟨e,fun j _ => e j⟩
      exact (undo a (markAt d t) (Int.le_refl _)).same
  have a := z d 0 (by omega)
  rwa [run,run,starts] at a

theorem outside (g : ∀j,j< -819 → run x d j=stock 99 (j+790)) (k : Nat) :
    x (left d-1-↑k)=bit (-↑k) := by
  rw [rewind g _ (by omega),←show run (base d) 0=base d by rfl,wave]
  apply bit.same
  unfold left
  omega

theorem Loaded.final (g : Loaded x ms i) (j : Int) (l : j< -819) :
    run x (anchor ms.length) j=stock 99 (j+790) := by
  have b := g.last.1 (j+790) (by omega)
  rwa [start,orbit,view,←run_add,show (-790:Int)+(j+790)=j by omega,low,if_pos (by omega)] at b

theorem Loaded.exterior (g : Loaded x ms i) (k : Nat) :
    x (left (anchor ms.length)-1-↑k)=bit (-↑k) := outside g.final k

end Rule30.HiddenTile.Holly.Home.Serial
