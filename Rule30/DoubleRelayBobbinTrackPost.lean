import Rule30.DoubleRelayBobbinTrackQuietDock
import Rule30.DoubleRelayBobbinTrackQuietBeam
import Rule30.TrackChimeCourierPort

/-! Admit the actual cell of an arbitrary running source to a
Courier flight. Install the western part from only the two boundary
histories strictly before the chosen opening. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post
open TrackChime.Courier (Port)
open HiddenTile.Fir (view)
open Quick.Seven.Library.Steer
open Quiet
set_option Elab.async false

variable (x : Row) (t k : Nat) (y : Row)

def here := (164:Int)+↑k
def start := here k-↑t
def pins (s : Fin t) := (run x s.val (start t k+↑s.val),run x s.val (start t k+↑s.val+1))

def target : Row := fun j => if j<here k-4 then y (j-(here k-4))
    else decide (j=here k-3 ∨ j=here k-2)

def west := Dock.west t (pins x t k) (here k-1) (target k y)
def mount : Row := fun j => if j<start t k then west x t k y j else x j
def face : Row := fun j => if j<here k then target k y j else run x t j

theorem common (z : Row) (a : pins x t k=pins z t k) (j : Int) (l : j<start t k) :
    mount x t k y j=mount z t k y j := by
  rw [mount,mount,if_pos l,if_pos l,west,west,a]

theorem keep (s : Nat) (j : Int) (l : start t k+↑s≤j) :
    run (mount x t k y) s j=run x s j :=
  light_cone (fun p a _ => if_neg (by omega))

theorem contact : run (mount x t k y) t=face x t k y := by
  let z := Back.repair x t (here k-1) (face x t k y)
  have a : ∀j>here k-1,face x t k y j=run x t j := fun _ l => if_neg (by omega)
  obtain ⟨f,g⟩ := Back.restore a
  have e : mount x t k y=z := by
    funext j
    rw [mount]
    split
    next l =>
      apply Dock.solve
      · intro r d
        change _=run (Back.repair x t (here k-1) (face x t k y)) t r
        rw [f,face,if_pos (by omega)]
      · intro s
        dsimp only [pins,start]
        rw [Int.sub_add_cancel]
        exact Prod.ext (g s.val (by omega) _ (by omega)).symm
          (g s.val (by omega) _ (by omega)).symm
      unfold start at l
      omega
    next l => exact (g 0 (by omega) _ (by unfold start at l;omega)).symm
  rw [e]
  exact f

def source (x : Row) (k : Nat) := view x (160+↑k)

theorem port {z : Row} (w : ∀j<here k,z j=target k y j) :
    Port (source z k) y (z (here k)) := by
  constructor
  · intro j l
    rw [source,view,w _ (by unfold here;omega),target,if_pos (by unfold here;omega)]
    congr 1
    unfold here
    omega
  intro j l
  rw [source,view,Int.zero_add]
  by_cases g : j=4
  · rw [g,show (160:Int)+↑k+↑(4:Nat)=here k by unfold here;omega]
    cases z (here k) <;> decide
  rw [w (160+↑k+↑j) (by unfold here;omega),target,if_neg (by unfold here;omega)]
  have e : (160+(↑k:Int)+↑j=here k-3 ∨ 160+(↑k:Int)+↑j=here k-2) ↔ (j=1 ∨ j=2) := by
    unfold here
    omega
  rw [show decide (160+(↑k:Int)+↑j=here k-3 ∨ 160+(↑k:Int)+↑j=here k-2)=
    decide (j=1 ∨ j=2) from decide_eq_decide.mpr e]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    cases z (here k) <;> decide

theorem raw :
    run (mount x t k y) t (here k)=run x t (here k) := by
  exact keep x t k y t _ (by unfold start;omega)

theorem launched :
    Port (source (run (mount x t k y) t) k) y (run x t (here k)) := by
  rw [←raw x t k y]
  apply port k y
  intro j l
  rw [contact,face,if_pos l]

theorem toggle :
    Port (source (Beam.veto (mount x t k y) t (here k)) k) y (!run x t (here k)) := by
  have a : Beam.veto (mount x t k y) t (here k) (here k)= !run x t (here k) := by
    rw [Beam.veto,if_pos rfl,raw]
  rw [←a]
  apply port k y
  intro j l
  rw [Beam.veto,if_neg (by omega),contact,face,if_pos l]

end Rule30.DoubleRelay.Bobbin.Track.Post
