import Rule30.DoubleRelayBobbinTrackSoloFencePast

/-! A direct finite compiler for the western control. Only the geometry and the strict boundary history are arguments. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Wire

variable {x y : Row} {u k d : Nat} {p : Past u k}

def trial (u k : Nat) (p : Past u k) (y : Row) (d : Nat) :=
  let graph := lower u k p y
  let atLaunch := graph (u+k)
  let i := (11:Int)-↑d
  if d<u+2*k then
    if d%2=u%2 then
      if d≤u+k then graph d i else Ruler.frame atLaunch (d-(u+k)) i
    else Ruler.frame atLaunch ((d-u-1)/2) i
  else Ruler.frame (set atLaunch (11-↑u) true) (d-(u+k)) i

theorem agrees (a : pins u k x=p) (b : ∀i<11-(u:Int),x i=y i)
    (j : u<d) (h : d<u+2*k+2) (z : 0<k) : choose u k x d=trial u k p y d := by
  have f (t : Nat) (l : t≤u+k) (i : Int) (r : i<11-(u:Int)) :
      Ruler.frame x t i=lower u k p y t i :=
    (lower_eq a t l i r).symm.trans (lower_same b t i r l)
  have g (n : Nat) (l : 2*n+u<d) :
      Ruler.frame (Ruler.frame x (u+k)) n (11-↑d)=
        Ruler.frame (lower u k p y (u+k)) n (11-↑d) :=
    light_cone (fun _ _ r => f _ (Nat.le_refl _) _ (by omega))
  unfold choose trial
  dsimp only
  split
  · split
    · rw [view,Nat.zero_add]
      split
      · exact f _ (by omega) _ (by omega)
      have e := g (d-(u+k)) (by omega)
      rwa [←Ruler.add,Nat.add_sub_of_le (by omega : u+k≤d)] at e
    rw [Ruler.add]
    exact g _ (by omega)
  exact covered (f _ (Nat.le_refl _)) (by omega) (by omega)

def attach (u : Nat) (x y : Row) : Row := fun i => if i<11-(u:Int) then y i else x i

theorem attach_pins (u k : Nat) (x y : Row) :
    pins u k (attach u x y)=pins u k x := by
  have f : ∀i≥11-(u:Int),attach u x y i=x i := fun _ h=>if_neg (by omega)
  funext t
  exact Prod.ext (Ruler.same f _ _ (Int.le_refl _)) (Ruler.same f _ _ (by omega))

theorem step (a : pins u k x=p) (y : Row)
    (j : u<d) (h : d<u+2*k+2) (z : 0<k) :
    put (choose u k) d (request u k d) (attach u x y)=
      attach u x (put (trial u k p) d (request u k d) y) := by
  have eq := agrees ((attach_pins u k x y).trans a)
    (y:=y) (fun _ v => if_pos v) j h z
  rw [put,put,eq]
  split
  · rfl
  funext i
  by_cases l : i<11-(u:Int)
  · simp [attach,Queue.Flare.Copy.flip,l]
  simp [attach,Queue.Flare.Copy.flip,l,show i≠11-↑d by omega]

theorem iterate (a : pins u k x=p) (y : Row) (n : Nat) (b : n≤2*k+1) (z : 0<k) :
    fill (choose u k) (u+1) (request u k) (attach u x y) n=
      attach u x (fill (trial u k p) (u+1) (request u k) y n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fill,fill,ih (by omega),step a _ (by omega) (by omega) z]

/-- The numerical control takes only the geometry and two histories
from times 0 through u+k−1. It starts from a blank western board. -/
def control (u k : Nat) (p : Past u k) :=
  fill (trial u k p) (u+1) (request u k) (fun _=>false) (2*k+1)

theorem load (a : pins u k x=p) (z : 0<k) : Installed u k (attach u x (control u k p)) := by
  have q := installed (attach u x (fun _=>false)) u k z
  rwa [patch,iterate a _ _ (by omega) z] at q

end Wire

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
