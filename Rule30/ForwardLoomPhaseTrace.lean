import Rule30.ForwardLoomPhaseOffset

/-! A raw upper band. Every cell at or below the moving
contact ray can be discarded. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (seed)
open Rotor.Front.Pair.Compass.Queue.Flare.Prefix (End)
open ForwardLoom.Duel (Layout)
open History (cut span)

structure Visit where
  m : Nat
  n : Nat
  b : Bool
  t : Nat
deriving DecidableEq, Repr

namespace Visit

def size (v : Visit) := Duel.size v.m v.n
def epoch (v : Visit) := rate v.m v.n v.b+v.t
def edge (v : Visit) := Layout.ridge program+(↑v.t-(plan v.m v.n).offset)
def pin (v : Visit) := (plan v.m v.n).tap-↑(ticks v.size)+↑v.t
def row (v : Visit) := run (start v.m v.n v.b) v.t
def ray (v : Visit) := Ruler.frame (seed program).x v.epoch
def Track (v : Visit) (x : Row) := ∀ i>v.pin,x i=v.row i

variable (v : Visit)

theorem tracked : v.Track v.row := fun _ _ => rfl

theorem last : End v.row v.edge := by
  rw [row,installed]
  exact Layout.edge ..

theorem placed : v.edge=Layout.ridge program+↑v.t-↑(ticks v.size)+↑(key v.size v.m) := by
  rw [edge,offset]
  unfold size
  omega

theorem distance : v.edge-v.pin=↑(span v.size) := by
  have a := History.depth v.size
  have g : cut v.size=-(↑((seed program).distance (Duel.address v.size+1)):Int) := by
    rw [cut,Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap,show (seed program).d=0 from rfl]
    omega
  have e : key v.size v.m=36+143*(plan v.m v.n).east+
      (seed program).distance (Duel.address v.size+1) := rfl
  rw [placed,pin,e,Layout.tap,ForwardLoom.Duel.location,span]
  unfold Layout.ridge
  omega

theorem physical (i : Int) (h : cut v.size≤i) :
    v.row (v.edge-(Layout.ridge program-i))=v.ray i := by
  rw [row,installed,edge,show Layout.ridge program+
    (↑v.t-(plan v.m v.n).offset)-(Layout.ridge program-i)=i+(↑v.t-(plan v.m v.n).offset) by omega]
  exact Layout.upper (plan v.m v.n)
    (shift v.size+Rotor.Front.Pair.Compass.Queue.launch 0 (Duel.raw v.m v.n v.b)) v.t i h

theorem above (i : Int) (h : Layout.ridge program<i) : v.ray i=false := by
  have a := History.depth v.size
  rw [←v.physical i (by unfold Layout.ridge at h;omega)]
  exact v.last.2 _ (by omega)

theorem margin : 0<span v.size := by
  have h := History.upperBound v.size
  unfold size Duel.size at *
  omega

variable {v} {x : Row}

theorem Track.last (h : v.Track x) : End x v.edge := by
  have a := v.distance
  have u := v.margin
  exact ⟨(h _ (by omega)).trans v.last.1, fun i hi => (h i (by omega)).trans (v.last.2 i hi)⟩

theorem Track.physical (h : v.Track x) (i : Int) (l : cut v.size<i) :
    x (v.edge-(Layout.ridge program-i))=v.ray i := by
  rw [h _ (by have g := v.distance;unfold span at g;omega)]
  exact v.physical _ (by omega)

theorem Track.after (h : v.Track x) (s : Nat) :
    Track {v with t:=v.t+s} (run x s) := by
  intro i l
  dsimp only [pin,size] at l
  dsimp only [row]
  rw [run_add]
  exact light_cone (fun k a _ => h _ (by unfold pin size;omega))

end Visit
end Rule30.SparseTag.Tuned
