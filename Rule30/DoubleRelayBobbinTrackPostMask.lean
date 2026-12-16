import Rule30.DoubleRelayBobbinTrackPostOrder

/-! One editable permit at A−2. The first five-cell launch aperture
is 01u0b. The courier carries u AND b after this gate. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Mask
open Quick.Seven.Library.Steer
open HiddenTile.Fir (view)
open Quiet
set_option Elab.async false

variable (x : Row) (t k : Nat) (u : Bool)

def control (k : Nat) := Fast.west 0 k
def plate : Row := fun j =>
  if j=here k-2 then u else target k (control k) j
def supply := Dock.west t (pins x t k) (here k-1) (plate k u)
def row : Row := fun j => if j<start t k then supply x t k u j else x j
def launch : Row := fun j => if j<here k then plate k u j else run x t j

theorem common (z : Row) (a : pins x t k=pins z t k) (j : Int) (l : j<start t k) :
    row x t k u j=row z t k u j := by
  rw [row,row,if_pos l,if_pos l,supply,supply,a]

theorem keep (s : Nat) (j : Int) (l : start t k+↑s≤j) :
    run (row x t k u) s j=run x s j :=
  light_cone (fun _ a _ => if_neg (by omega))

theorem contact : run (row x t k u) t=launch x t k u := by
  let z := Back.repair x t (here k-1) (launch x t k u)
  have a : ∀j>here k-1,launch x t k u j=run x t j := fun _ l => if_neg (by omega)
  obtain ⟨f,g⟩ := Back.restore a
  have e : row x t k u=z := by
    funext j
    rw [row]
    split
    next l =>
      apply Dock.solve
      · intro r d
        change _=run (Back.repair x t (here k-1) (launch x t k u)) t r
        rw [f,launch,if_pos (by omega)]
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

structure Pin (z y : Row) (a b : Bool) : Prop where
  left : ∀j : Int,j<0 → z j=y j
  one : z 0=false
  two : z 1=true
  tag : z 2=a
  four : z 3=false
  bit : z 4=b

theorem port {z : Row} (f : ∀j<here k,z j=plate k u j) :
    Pin (source z k) (control k) u (z (here k)) := by
  constructor
  · intro j l
    rw [source,view,f _ (by unfold here;omega),plate,if_neg (by unfold here;omega),
      target,if_pos (by unfold here;omega)]
    congr 1;unfold here;omega
  · rw [source,view,f _ (by unfold here;omega),plate,if_neg (by unfold here;omega),
      target,if_neg (by unfold here;omega),decide_eq_false (by unfold here;omega)]
  · rw [source,view,f _ (by unfold here;omega),plate,if_neg (by unfold here;omega),
      target,if_neg (by unfold here;omega),decide_eq_true (by unfold here;omega)]
  · rw [source,view,f _ (by unfold here;omega),plate,if_pos (by unfold here;omega)]
  · rw [source,view,f _ (by unfold here;omega),plate,if_neg (by unfold here;omega),
      target,if_neg (by unfold here;omega),decide_eq_false (by unfold here;omega)]
  rw [source,view,show (160:Int)+↑k+4=here k by unfold here;omega]

theorem raw : run (row x t k u) t (here k)=run x t (here k) :=
  keep _ _ _ _ _ _ (by unfold start;omega)

theorem flag : run (row x t k u) t (here k-2)=u := by
  rw [contact,launch,if_pos (by omega),plate,if_pos rfl]

theorem ready : Pin (source (run (row x t k u) t) k) (control k) u (run x t (here k)) := by
  rw [←raw x t k u]
  exact port k u (fun j l => by rw [contact,launch,if_pos l])

theorem toggle :
    Pin (source (Beam.veto (row x t k u) t (here k)) k) (control k) u (!run x t (here k)) := by
  have a : Beam.veto (row x t k u) t (here k) (here k)= !run x t (here k) := by
    rw [Beam.veto,if_pos rfl,raw]
  rw [←a]
  exact port k u (fun j l => by rw [Beam.veto,if_neg (by omega),contact,launch,if_pos l])

theorem invert :
    Pin (source (Beam.veto (row x t k u) t (here k-2)) k) (control k) (!u)
      (run x t (here k)) := by
  have a : Beam.veto (row x t k u) t (here k-2) (here k)=run x t (here k) := by
    rw [Beam.veto,if_neg (by omega),raw]
  rw [←a]
  apply port
  intro j l
  rw [Beam.veto,contact,launch,if_pos l,plate,plate]
  split <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Mask
