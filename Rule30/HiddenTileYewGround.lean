import Rule30.HiddenTileYewTransfer

/-! Storage for an arbitrary list of ordinary generated bits. A
further raw job will supply the read signal. The spacing of the
receivers depends only on the remaining number of jobs. -/
namespace Rule30.HiddenTile.Yew
open Routing.Op (Pins)
open Difference.Pivot.Port (Card)
open Fir (view)
open Ruler (frame)

def reserve (v : Nat) := 2*(v+wait (gap v))+4
def size : Nat → Nat
  | 0 => 21692
  | d+1 => width (gap (size d)) (reserve (size d))
def loc (cs : List Bool) := gap (size cs.length)
def stamp (b : Bool) : Card := ⟨b,b⟩
def blank : Row := fun _ => false
def ground (q : Card) : List Bool → Row
  | [] => panel q blank
  | b::cs => panel (stamp b) (fixed (loc cs) (ground q cs))

def Ready (x : Row) (q : Card) (cs : List Bool) :=
  Pins x (size cs.length) (ground q cs)

variable {x y : Row} {b : Bool} {q : Card} {cs : List Bool} {n : Nat}

theorem support (d : Nat) : 21692≤size d := by
  cases d
  · exact Nat.le_refl _
  rw [size,width];omega

theorem stamp.use (s b : Bool) : (stamp b).use s=b := by
  cases s <;> cases b <;> rfl

theorem loc.ready (cs : List Bool) : 2^size cs.length ∣ loc cs+3 := by
  have a : 0<2^size cs.length := Nat.pow_pos (by decide)
  exact ⟨3,by unfold loc gap;omega⟩

theorem ground.top (q : Card) (cs : List Bool) : ground q cs (-1)=false := by
  cases cs <;> rw [ground,panel.top]

theorem Ready.loaded (h : Ready x q (b::cs)) :
    Loaded x (x 0) (stamp b) (loc cs) (reserve (size cs.length)) (ground q cs) := by
  rw [Ready,Pins,List.length_cons,size,ground] at h
  exact ⟨rfl,h⟩

theorem Ready.window (h : Ready x q (b::cs)) :
    Spruce.Window (Oak.window x) b := by
  have a := h.loaded.window
  rwa [stamp.use] at a

theorem Ready.value (h : Ready x q (b::cs)) : Cedar.occupied (Oak.window x) ↔ b=true :=
  (Cedar.transcript h.window 0).2.2.2.2.2

theorem Ready.sends (h : Ready x q (b::cs)) :
    Armed (outlet x) b (loc cs) (reserve (size cs.length)) (ground q cs) := by
  have a := h.loaded.sends
  rwa [stamp.use] at a

theorem Armed.resume (h : Armed x b (loc cs) (reserve (size cs.length)) (ground q cs)) :
    Ready (dock x (loc cs) b) q cs := by
  intro i lo hi
  by_cases f : i= -1
  · rw [f,h.arrive.2.1,ground.top]
  have p : i< -1 := by omega
  rw [h.memo (by unfold reserve;omega) p]
  cases b
  · exact (closed.clock (ground q cs) _ (loc.ready cs) i (by omega)).trans (if_pos p)
  rw [pause,if_pos rfl,Ruler.origin,closed,if_pos p]

theorem Ready.next (h : Ready x q (b::cs)) :
    Ready (pass x (loc cs) b) q cs := h.sends.resume

theorem Ready.keep (a : Ready x q (b::cs)) (d : Ready y q (b::cs))
    {j : Int} (e : Edge x y j) (l : j< -↑(size (b::cs).length)) :
    Edge (pass x (loc cs) b) (pass y (loc cs) b) (j+↑(stride (loc cs))) ∧
    j+↑(stride (loc cs))< -↑(size cs.length) := by
  have f : Pins y 21660 (panel (stamp b) (fixed (loc cs) (ground q cs))) := by
    intro i p g
    exact d.loaded.2 _ (by unfold width;omega) g
  rw [List.length_cons,size,width] at l
  change j< -↑(22999+423*loc cs+reserve (size cs.length):Nat) at l
  unfold reserve at l
  exact ⟨e.transfer (by unfold ray;omega) a.sends d.sends f,by unfold stride;omega⟩

end Rule30.HiddenTile.Yew
