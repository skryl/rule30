import Rule30.HiddenTileYewClasp

/-! The same two rays are quiet until the chosen arrival.
Their first bit down is a common start signal for both arrivals. -/
namespace Rule30.HiddenTile.Yew
open Rotor.Front.Pair.Compass (Clean Lane Form bit stock)
open Ruler (frame)
open Elm (Sent)

def ray (n : Nat) : Int := -1339-423*↑n
def delay (n : Nat) (b : Bool) := if b then 1152+369*n else 1455+470*n

variable {x : Row} {a j : Int} {t d u n : Nat} {b : Bool}

theorem Clasp.before (h : Clasp (frame x u) j b (t+u) d)
    (e : Clean x t u a) (l : j≤a) : Clasp x j b t (u+d) := by
  have g := h.2
  rw [←Ruler.add] at g
  refine ⟨?_,g⟩
  intro r p i
  by_cases q : r<u
  · exact e _ q _ (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [Ruler.add,←Nat.add_assoc]
  exact h.1 _ (by omega) i

private theorem near (g : Sent x b) (l : u≤55) (n : Nat) :
    Clean x 63 u (ray n) := by
  intro r p i e
  have s : frame x r i=frame (stock 63) r i := by
    unfold frame
    apply light_cone
    intro k _ h
    rw [g.1 _ (by unfold ray at *;omega),Elm.wall,if_pos (by unfold ray at *;omega)]
  exact s.trans (congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase _ _) i)

theorem channel (g : Sent x b) (n : Nat) : Clasp x (ray n) b 63 (delay n b) := by
  cases b
  · obtain ⟨p,e⟩ := g.right.right (139+47*n)
    rw [show ray n= -80-9*↑(139+47*n:Nat)-8 by unfold ray;omega,
      show delay n false=54+(10*(139+47*n)+11) by simp [delay];omega]
    exact ((right p).before e (by omega)).before (near g (by decide) n)
      (by unfold ray;omega)
  obtain ⟨p,e⟩ := g.left.left (26+9*n)
  rw [show ray n= -86-47*↑(26+9*n:Nat)-31 by unfold ray;omega,
    show delay n true=55+(41*(26+9*n)+31) by simp [delay];omega]
  exact ((left p).before e (by omega)).before (near g (by decide) n)
    (by unfold ray;omega)

theorem down (n : Nat) (b : Bool) : stock (63+delay n b) (ray n)=true := by
  rw [stock,bit.same (j:=1) (by cases b <;> simp [ray,delay] <;> omega)]
  decide

theorem first (h : Clasp x (ray n) b 63 (delay n b)) (l : t≤delay n b) :
    frame x t (ray n)≠stock (63+t) (ray n) ↔ t=delay n b := by
  rcases Nat.lt_or_eq_of_le l with p|rfl
  · have e := h.1 _ p ⟨0,by decide⟩
    dsimp only at e
    rw [Int.natCast_zero,Int.add_zero] at e
    rw [e]
    exact iff_of_false (by simp) (by omega)
  rw [down,h.2.1]
  simp

end Rule30.HiddenTile.Yew
