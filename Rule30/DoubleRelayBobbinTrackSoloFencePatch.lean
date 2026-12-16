import Rule30.DoubleRelayBobbinTrackSoloFenceWire
import Rule30.DoubleRelayBobbinTrackSoloFenceClock

/-! Construct the literal western launch interval while reserving every other sample for the stationary detector. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Wire

/-- Test one depth at a time. The odd depths target the westgoing
predecessors. The even depths keep the stationary history quiet.
The final two depths supply a low pair on the high-input trial. -/
def choose (u k : Nat) (x : Row) (d : Nat) :=
  if d<u+2*k then
    if d%2=u%2 then view 0 x d
    else Ruler.frame x (u+k+(d-u-1)/2) (11-↑d)
  else Ruler.frame (set (Ruler.frame x (u+k)) (11-↑u) true) (d-(u+k)) (11-↑d)

def request (u k d : Nat) := decide (d<u+2*k ∧ d%2=u%2)

def patch (u k : Nat) (x : Row) :=
  fill (choose u k) (u+1) (request u k) x (2*k+1)

variable {x y : Row} {d : Nat}

theorem port (u k : Nat) (p : 0<k) : Port (choose u k) := by
  constructor
  · intro x y d a
    unfold choose
    split
    · split
      · exact (direct 0).same a
      exact Ruler.same a.through _ _ (Int.le_refl _)
    apply Ruler.same (a:=11-↑d) _ _ _ (Int.le_refl _)
    intro i l
    rw [set,set,Ruler.same a.through _ i l]
  intro x y d a
  unfold choose
  split
  · split
    · exact (direct 0).diff a
    exact (Ruler.front a _).1
  rename_i l
  have e := Ruler.front a (u+k)
  refine (Ruler.front (j:=11-↑d) ?_ (d-(u+k))).1
  constructor
  · rw [set,set,if_neg (by omega),if_neg (by omega)]
    exact e.1
  intro i h
  rw [set,set,e.2 i h]

theorem keep (x : Row) (u k : Nat) (p : 0<k) :
    Keep x (patch u k x) (u+1) :=
  (filled (port u k p) (u+1) (request u k) x (2*k+1)).1

def Installed (u k : Nat) (x : Row) :=
  ∀d,u<d → d<u+2*k+2 → choose u k x d=request u k d

theorem installed (x : Row) (u k : Nat) (p : 0<k) : Installed u k (patch u k x) := by
  intro d l h
  exact (filled (port u k p) (u+1) (request u k) x (2*k+1)).2 d l (by omega)

variable {u k : Nat}

theorem Installed.transport (h : Installed u k x) (a : Keep x y (u+2*k+2))
    (p : 0<k) : Installed u k y :=
  fun d l b => ((port u k p).same (a.small (by omega : d+1≤u+2*k+2))).symm.trans (h d l b)

theorem Installed.quiet (h : Installed u k x) (l : u<d) (b : d<u+2*k)
    (e : d%2=u%2) : run x d 11=true := by
  have f := h d l (by omega)
  rwa [choose,if_pos b,if_pos e,view_eq,request,decide_eq_true (And.intro b e)] at f

theorem Installed.low (h : Installed u k x) : Open (run x (u+k)) (11+↑k) k := by
  intro j l
  let r := u+2*j+1
  have f := h r (by unfold r;omega) (by unfold r;omega)
  have a : r<u+2*k := by unfold r;omega
  have b : r%2≠u%2 := by unfold r;omega
  rw [choose,if_pos a,if_neg b,request,decide_eq_false (by omega),Ruler.frame,
    show (r-u-1)/2=j by unfold r;omega,run_add] at f
  rwa [show (11:Int)-↑r+↑(u+k+j:Nat)=11+↑k-↑j-1 by unfold r;omega] at f

theorem Installed.closes (h : Installed u k x) (p : 0<k) (j : Nat) (b : j≤1) :
    run (set (run x (u+k)) (11+↑k) true) (k+j) 11=false := by
  let r := u+2*k+j
  have f := h r (by unfold r;omega) (by unfold r;omega)
  have a : ¬r<u+2*k := by unfold r;omega
  have e : set (Ruler.frame x (u+k)) (11-↑u) true=
      HiddenTile.Fir.view (set (run x (u+k)) (11+↑k) true) (↑(u+k:Nat)) := by
    funext i
    rw [set,Ruler.frame,HiddenTile.Fir.view,set,Int.add_comm i]
    split <;> split <;> first | rfl | omega
  rw [choose,if_neg a,request,decide_eq_false (by omega),e,Ruler.frame,
    HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show ↑(u+k:Nat)+((11:Int)-↑r+↑(r-(u+k):Nat))=11 by unfold r;omega,
    show r-(u+k)=k+j by unfold r;omega] at f
  exact f

theorem Installed.load (h : Installed u k x) (p : 0<k) : Loaded (run x (u+k)) k :=
  ⟨h.low,h.closes p 0 (by decide),h.closes p 1 (by decide)⟩

end Wire

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
