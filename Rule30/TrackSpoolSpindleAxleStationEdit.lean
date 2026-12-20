import Rule30.TrackSpoolSpindleAxleStationTest

/-!
The changed trial starts from the actual evolved row, including the
unchanged cap. It differs in just the one generated cell. No second
inversion of the western tape or clock reset is used.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open HiddenTile.Cascade (set)
open Watch.Four.Rail (Same)
open Ruler (frame background)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6100

def cell (j z : Int) (T u n : Nat) := z+6+↑u-(j+point T n)
def trial (x : Row) (j z : Int) (T u n : Nat) (d : Bool) :=
  set (run (instrument (view x j) T n) u) (cell j z T u n) d

variable {x : Row} {L T u n : Nat} {j z : Int} {d : Bool}

theorem beforeEdit (g : Beats T) (e : u≤T) (l : j≤z)
    (a : Same (view x j) background (-↑(22*T:Nat))) (i : Int) (b : i≤↑(T-u:Nat)) :
    trial x j z T u n d i=run (close (cutoff T n) clock) u i := by
  have p := g.2
  rw [trial,HiddenTile.Cascade.set,if_neg (by unfold cell point;omega)]
  apply light_cone
  intro w _ hi
  rw [instrument,close,close]
  split
  · rfl
  rw [seat,←anchor T n,view,view]
  exact a _ (by unfold point;omega)

theorem free (x : Row) (j : Int) (T u n : Nat) (i : Int)
    (l : ↑u-↑(cutoff T n)≤i) :
    run (instrument (view x j) T n) u i =
      frame x u (j+point T n-↑u+i) := by
  rw [instrument,front l,seat,moved,moved,frame]
  congr 1
  omega

theorem suffix (i : Int) (l : ↑u-↑(cutoff T n)≤i) :
    trial x j z T u n d i =
      view (Reel.change (frame x u) z d) (j+point T n-↑u) i := by
  rw [trial,HiddenTile.Cascade.set,free _ _ _ _ _ i l,view,Reel.change,HiddenTile.Cascade.set]
  by_cases h : i=cell j z T u n
  · rw [if_pos h,if_pos (by unfold cell at h;omega)]
  rw [if_neg h,if_neg (by unfold cell at h;omega)]

theorem enter (g : Beats T) (e : u≤T) (l : j≤z)
    (a : Same (view x j) background (-↑(22*T:Nat)))
    (h : Launch (frame (Reel.change (frame x u) z d) (T-u)) j L (!d)) :
    Test (trial x j z T u n d) T u n d := by
  refine ⟨g,e,beforeEdit g e l a,_,_,⟨h.near,h.blank⟩,?_⟩
  intro v b
  let y := Reel.change (frame x u) z d
  have w : run (trial x j z T u n d) (T-u+v) 0 =
      run (view y (j+point T n-↑u)) (T-u+v) 0 :=
    light_cone (fun i r _ => suffix i (by unfold cutoff;omega))
  rw [w,moved,focus,view,←Ruler.add,frame]
  congr 1
  omega

end Rule30.TrackSpool.Spindle.Axle.Station
