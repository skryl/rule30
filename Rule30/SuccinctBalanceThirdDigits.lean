import Rule30.SuccinctBalanceThirdPad

/-! Binary digits of the complete charge. Four incoming counts
give four different local words at a single observation time.
These words feed a zero test and a test for count one. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Triple
open Rearm (Machine West)

attribute [local irreducible] Rule30.run
set_option maxHeartbeats 17000000
set_option maxRecDepth 6900

def phase (k : Nat) :=
  if 29*k≤71 then Rings.advance ((Rim.stage 3).take (71-29*k)) (Pilot.plate true)
  else Rings.advance (Rearm.carrier 0 71) (Pilot.plate true)

variable {x : Row} {s : RingScan.Tape} {n k t : Nat} {o : Int}

theorem ready (h : Machine x n k (spare (Pilot.setup true s))) :
    Strip (frame x 1535) (n+2145) 645 (phase k) := by
  obtain ⟨d,c⟩ := boostedPad (s:=Pilot.load true s) h
  rw [Ruler.add] at c
  have g := Pilot.loaded (b:=true) d.west
  rw [phase,show 1535=1464+71 by decide,Ruler.add]
  split
  next a =>
    have f := g.wait (Strip.cycle (Pilot.quiet true).1) d.live (Nat.le_refl k)
    have p : Shows (frame (frame x 1464) (29*k)) (n+2145) ((Rim.stage 3).take (71-29*k)) := by
      intro i u
      rw [List.getElem_take]
      exact c i (by rw [List.length_take] at u;omega)
    have y := f.apply p
    rw [List.length_take,Nat.min_eq_left (by rw [show (Rim.stage 3).length=79 by decide];omega :
      71-29*k≤(Rim.stage 3).length),←Ruler.add,Nat.add_sub_of_le a] at y
    exact y
  next a =>
    have f : Before (frame x 1464) (n+2145) 0 71 := fun i u => d.live.prior _ (by omega)
    have y := g.apply f.seen
    rw [show (Rearm.carrier 0 71).length=71 by simp [Rearm.carrier]] at y
    exact y

def wordAt (x : Row) (o : Int) (k : Nat) :=
  x (o-2)=true ∧ x (o-1)=k.testBit 1 ∧ x o=k.testBit 0 ∧
    x (o+1)=k.testBit 1 ∧ x (o+2)=true

theorem truth : ∀k : Fin 4,
    let z := phase k.val
    z.testBit 15=true ∧ z.testBit 14=k.val.testBit 1 ∧ z.testBit 13=k.val.testBit 0 ∧
    z.testBit 12=k.val.testBit 1 ∧ z.testBit 11=true := by
  decide +kernel

theorem read (a : Machine x n k (spare (Pilot.setup true s))) (e : k<4) :
    wordAt (frame x 1535) (-↑(n+2158:Nat)) k := by
  have g (i : Nat) (l : i<645) :
      frame x 1535 (-↑(n+2145+i:Nat))=(phase k).testBit i := ready a _ l
  rw [wordAt,show (-↑(n+2158:Nat):Int)-2= -↑(n+2145+15:Nat) by omega,
    show (-↑(n+2158:Nat):Int)-1= -↑(n+2145+14:Nat) by omega,
    show (-↑(n+2158:Nat):Int)+1= -↑(n+2145+12:Nat) by omega,
    show (-↑(n+2158:Nat):Int)+2= -↑(n+2145+11:Nat) by omega,
    show n+2158=n+2145+13 by omega,g 15 (by decide),g 14 (by decide),g 13 (by decide),
    g 12 (by decide),g 11 (by decide)]
  exact truth ⟨k,e⟩

theorem consume (a : wordAt (run x t) o k) (e : k<4) :
    let y := run x (t+1)
    (run x t o).toNat+2*(run x t (o+1)).toNat=k ∧
    y (o-1)=decide (k=0) ∧ y o=decide (k=1) ∧ y (o+1)= !k.testBit 0 := by
  obtain ⟨r,s,v,w,z⟩ := a
  simp only [Rule30.run,Rule30.step,localRule,show o-1-1=o-2 by omega,
    show o-1+1=o by omega,show o+1-1=o by omega,show o+1+1=o+2 by omega,r,s,v,w,z]
  have l : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases l with rfl|rfl|rfl|rfl <;> decide

end Product.Balance.Triple

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
