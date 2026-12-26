import Rule30.SuccinctBalanceHistory

/-! Load two bits adjacent to the incoming charge. Only these two
sites change. Their load depends on one of 29 phases and on the
independent extra digit. In particular it uses neither table value. -/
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
namespace Product.Balance.Quad
open Rearm (Machine West)
namespace Pins
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
attribute [local irreducible] Rule30.run

def patch (d : Nat) := Pilot.plate true ^^^ (d <<< 6)
def pair (d p : Nat) := (phaseAt (patch d) 0 p >>> 6)%4
def tick (p : Nat) := tip (phaseAt (Pilot.plate true) 0 p) 6
def offset (t r : Nat) := (28*t+r)%29

theorem beat : ∀d : Fin 4,∀p : Fin 29,
    Rings.next (tick p.val) (pair d.val p.val)%2^2=pair d.val ((p.val+1)%29) := by
  decide +kernel

def print (x : Row) (n t d : Nat) : Row := fun i =>
  if i= -↑(n+6:Nat) then (pair d (offset t 0)).testBit 0
  else if i= -↑(n+7:Nat) then (pair d (offset t 0)).testBit 1
  else x i

variable {x y : Row} {t n r i d : Nat}

theorem apart (x : Row) (n t d : Nat) (i : Int)
    (e : i≠ -↑(n+6:Nat)) (g : i≠ -↑(n+7:Nat)) :
    print x n t d i=x i := by rw [print,if_neg e,if_neg g]

theorem east (x : Row) (n t d : Nat) :
    ∀i≥ -↑(n+5:Nat),print x n t d i=x i :=
  fun _ _ => apart _ _ _ _ _ (by omega) (by omega)

theorem start (x : Row) (n t d : Nat) :
    Strip (print x n t d) (n+6) 2 (pair d (offset t 0)) := by
  intro i e
  change print x n t d (-↑(n+6+i:Nat))=_
  rw [print]
  have v : i=0 ∨ i=1 := by omega
  rcases v with rfl|rfl
  · rw [if_pos (by omega)]
  rw [if_neg (by omega),if_pos (by omega)]

theorem wait (p : Waiting x y n t) (l : 2≤n)
    (a : Strip (frame x t) n 645 (Pilot.plate true))
    (b : ∀i j,West (frame y (i+29*j)) 2=West (frame y i) 2)
    (e : r≤t) : Strip (frame x r) n 645 (phaseAt (Pilot.plate true) 0 (offset t r)) := by
  have c : Strip (frame y t) n 645 (Pilot.plate true) := by
    rw [Strip,←p.1 t (Nat.le_refl _)]
    exact a
  have u := pilotPass.still c (t:=28*t+r) (fun i _ => p.2 i)
  rw [←Ruler.add,show t+(28*t+r)=r+29*t by omega,Strip,
    Tile.farther (b r t) l,←p.1 r e] at u
  exact u

theorem aligned (p : Waiting x y n t) (l : 2≤n)
    (a : Strip (frame x t) n 645 (Pilot.plate true))
    (b : ∀i j,West (frame y (i+29*j)) 2=West (frame y i) 2)
    (f : d<4) (e : r≤t) :
    Strip (frame (print x n t d) r) (n+6) 2 (pair d (offset t r)) := by
  induction r with
  | zero => rw [Ruler.origin];exact start _ _ _ _
  | succ r ih =>
    have s := wait p l a b (r:=r) (by omega)
    have g := (s.take (by decide : 6≤645)).out (by decide)
    have z : trit (frame (print x n t d) r) (n+6) 0=tick (offset t r) := by
      rw [←show trit (frame x r) (n+6) 0=tick (offset t r) from g,
        Quad.Pulse.Beat.Toggle.trit,Quad.Pulse.Beat.Toggle.trit,Ruler.origin,Ruler.origin,
        Ruler.same (east x n t d) _ _ (by omega),Ruler.same (east x n t d) _ _ (by omega)]
    have u := ((ih (by omega)).step z).residue (beat ⟨d,f⟩ ⟨offset t r,by unfold offset;omega⟩)
    rw [←Ruler.add,show (offset t r+1)%29=offset t (r+1) by unfold offset;omega] at u
    exact u

end Pins
end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
