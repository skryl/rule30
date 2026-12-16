import Rule30.ForwardLoomBraidBell110LadderAlarm

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass (bit)


/-- Physical time when even a terminal miss reaches the low field. -/
def span (n : Nat) := period*n+11084
def phase (n : Nat) : Int := 818+11*99-10*↑(span n)
def cut (n : Nat) : Int := -10-2*↑(span n)

theorem restored (n : Nat) (east : Row) (i : Int) (l : i+↑(span n)< -10) :
    run (install n east) (span n) i=stock 99 (i+818) := by
  induction n generalizing i with
  | zero =>
    have r := (init 0 east).last.release.full.1 (i+818) (by unfold span at *;omega)
    rw [active,view,←run_add,show (-818:Int)+(i+818)=i by omega,
      low,if_pos (by unfold span at *;omega)] at r
    exact r
  | succ n ih =>
    have a : span (n+1)=period+span n := by unfold span;rw [Nat.mul_succ];omega
    rw [a] at l ⊢
    rw [run_add,←ih _ (by unfold period at *;omega)]
    apply light_cone
    intro j _ u
    have h := (init (n+1) east).next.1 (j+9) (by unfold period at *;omega)
    have r := (init n east).1 (j+9) (by unfold period at *;omega)
    rw [view,show (-9:Int)+(j+9)=j by omega] at h r
    exact h.trans r.symm

theorem diagonal (n : Nat) (east : Row) (i : Int) (l : i<cut n) :
    Ruler.frame (install n east) (span n) i=stock (span n) (i+phase n) := by
  rw [Ruler.frame,restored _ _ _ (by unfold cut at *;omega),stock,stock]
  apply bit.same
  unfold phase
  omega

theorem continueWall (n : Nat) (east : Row) (u : Nat) (i : Int) (l : i+2*↑u<cut n) :
    Ruler.frame (install n east) (span n+u) i=stock (span n+u) (i+phase n) := by
  rw [Ruler.add,←Rotor.Front.Pair.Compass.DoubleTape.phase]
  rw [Ruler.frame,Ruler.frame]
  have z : run (view (Ruler.frame (install n east) (span n)) (-phase n)) u (i+phase n+↑u)
      =run (stock (span n)) u (i+phase n+↑u) := by
    apply light_cone
    intro j _ h
    rw [view,diagonal _ _ _ (by omega),show -phase n+j+phase n=j by omega]
  rw [view_run,view,show -(phase n)+(i+phase n+↑u)=i+↑u by omega] at z
  exact z

theorem discrepancy (n : Nat) (east : Row) (t : Nat) (o : t%101≠0) :
    ∃i : Int,cut n-101-2*↑t≤i ∧
      Ruler.frame (install n east) (span n) i ≠ Ruler.frame (install n east) (span n+t) i := by
  let v := witness (t%101)
  have l := aperiodic ⟨t%101,by omega⟩ o
  let b : Int := cut n-101-2*↑t
  let i : Int := b+((↑v-(95+(b+phase n)+11*↑(span n)))%101)
  have u : cut n-101-2*↑t≤i ∧ i+2*↑t<cut n := by unfold i b;omega
  refine ⟨i,u.1,?_⟩
  rw [diagonal _ _ _ (by omega),continueWall _ _ _ _ u.2,stock,stock,
    bit.same (j:=v) (by unfold i;omega),
    bit.same (i:=95+(i+phase n)+11*↑(span n+t:Nat)) (j:=v+11*↑(t%101:Nat)) (by unfold i;omega)]
  exact l

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
