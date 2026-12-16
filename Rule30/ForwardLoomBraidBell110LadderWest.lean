import Rule30.ForwardLoomBraidBell110LadderBack

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass (bit)
open Rotor.Front.Pair.Compass.DoubleTape

/-- Any row with this field in its future already had the corresponding
period-101 west. At most 24 extra sites are needed per reversed tick. -/
theorem reverse (x : Row) (t : Nat) (z b : Int)
    (h : ∀j,j<b → Ruler.frame x t j=stock t (j+z)) :
    ∀i,i+24*↑t<b → x i=stock 0 (i+z) := by
  let y := view (stock 0) z
  have good (u : Nat) (j : Int) : Ruler.frame y u j=stock u (j+z) := by
    rw [show y=view (stock 0) z from rfl,Ruler.frame,view_run,view,
      show z+(j+↑u)=j+z+↑u by omega,←Ruler.frame,
      Rotor.Front.Pair.Compass.DoubleTape.phase,Nat.zero_add]
  induction t generalizing b with
  | zero =>
    rw [Ruler.origin] at h
    exact fun i l => h i (by omega)
  | succ t ih =>
    intro i l
    apply ih (b:=b-24) _ _ (by omega)
    intro a m
    obtain ⟨j,p,q,r,s,v⟩ := sync z a (t+1)
    have f : Ruler.frame x t j=true :=
      resolve _ _ _ ((h _ (by omega)).trans r) ((h _ (by omega)).trans s)
        ((h _ (by omega)).trans v)
    have g : Ruler.frame y t j=true :=
      resolve _ _ _ ((good _ _).trans r) ((good _ _).trans s) ((good _ _).trans v)
    exact (leftward x y t j (fun k e => (h k (by omega)).trans (good _ _).symm) f g a p).trans
      (good _ _)

def bottom (n : Nat) := cut n-24*↑(span n)

theorem exterior (n : Nat) (east : Row) (i : Int) (l : i<bottom n) :
    install n east i=stock 0 (i+phase n) :=
  reverse _ _ _ _ (diagonal n east) i (by unfold bottom at l;omega)

theorem repeated (n : Nat) (east : Row) (i : Int) (l : i<bottom n) :
    install n east (i-101)=install n east i := by
  rw [exterior _ _ _ (by omega),exterior _ _ _ l,stock,stock]
  exact bit.same (by omega)

theorem commonWest (n k : Nat) (east west : Row) (i : Int)
    (l : i<bottom (n+101*k)) :
    install (n+101*k) east i=install n west i := by
  have u : i<bottom n := by unfold bottom cut span period at *;omega
  rw [exterior _ _ _ l,exterior _ _ _ u,stock,stock]
  exact bit.same (by unfold phase span period;omega)

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
