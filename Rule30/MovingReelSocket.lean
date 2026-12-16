import Rule30.MovingReelLift
import Rule30.CyclicScanShuttlePair

/-! Two Holly rotations select launch phase zero exactly when
the three returning pins encode the logical triple 110. The
common twelve-tick landing converts the four arrivals back to pins. -/
namespace Rule30.MovingReel
open CyclicScan ForwardLoom.Braid HiddenTile
open Routing (Op)
open Routing.Op (LeftEq Pins readied preserve)

def encodePair (z : Twin.Bits) : Twin.Bits := (z.1 == z.2,z.1)

def spins : Holly.Code := [0,0]

def departure (z : Twin.Bits) := Holly.apply spins (Shuttle.Dual.phase (encodePair z))
def arrival (z : Twin.Bits) := Holly.Home.Nine.arrive (departure z)

theorem departure.zero (z : Twin.Bits) : departure z=0 ↔ (datum z).a=true := by
  rcases z with ⟨a,b⟩;decide +revert +kernel

def settle : Op := ⟨12,15,4059,11⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 18000 in
theorem settle.safe : settle.Safe := Twin.protectedOp (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1800000 in
theorem settle.test : ∀a b : Bool,
    3+2*12≤15+(Holly.width (arrival (a,b))+2) ∧
    ∀j : Fin 4, Relay.test settle (Holly.width (arrival (a,b))) 3
      (Holly.data (arrival (a,b)))
      (pins (datum (a,b)).a (datum (a,b)).b (datum (a,b)).c) j.val=true := by decide +kernel

variable {x y : Row} {z : Twin.Bits} {n : Nat}

theorem settle.land (h : Holly.Held x (settle.load y) (arrival z)) :
    LeftEq (Twin.after x 12 (-3)) y ∧ (datum z).placed (Twin.after x 12 (-3)) := by
  obtain ⟨a,g⟩ := readied settle.safe h.base
  rw [show Twin.after x 12 (-3)=settle.turn x from (Twin.turn settle x (-3) (by decide)).symm]
  obtain ⟨f,w⟩ := settle.test z.1 z.2
  exact ⟨g,Relay.act (k:=2) a h.word f w⟩

def eastbound (y : Row) := Shuttle.flight 112 (settle.load y)
def ignition (y : Row) := Shuttle.Dual.rise.load (Holly.load spins (eastbound y))

theorem ignition.same (h : Pins x n y) : Pins (ignition x) (13013+n) (ignition y) := by
  have a := Shuttle.flightSame 112 (preserve settle.safe h)
  have c : Pins (Holly.load spins (eastbound x)) (38+(Shuttle.advance 112+(15+n)))
      (Holly.load spins (eastbound y)) := by
    intro i p q
    apply Holly.Home.loadSame _ q
    intro j r t
    change i+19*↑(2:Nat)≤j at r
    exact a _ (by change -((Shuttle.advance 112+(15+n):Nat):Int)≤j;omega) t
  have u := preserve Shuttle.Dual.riseSafe c
  rw [show Shuttle.Dual.rise.width=30 by rfl,
    show 30+(38+(Shuttle.advance 112+(15+n)))=13013+n by unfold Shuttle.advance;omega] at u
  exact u

theorem ignition.fire (h : Shuttle.Dual.Written x (ignition y) (encodePair z)) :
    Holly.Held (Twin.after x 44 (-24)) (eastbound y) (departure z) := by
  have a := Shuttle.Dual.Written.start (y:=Holly.load spins (eastbound y)) h
  have b := Holly.Held.step (a:=spins) (y:=eastbound y) a
  have e : Recurrent.frame (Twin.after x 18 (-12)) (Holly.cost spins)=
      Twin.after (Twin.after x 18 (-12)) 26 (-12) := by
    funext i
    rw [Recurrent.frame,Twin.after,Twin.after,view,show Holly.cost spins=2 by rfl]
    congr 1 <;> omega
  rw [e,Twin.combine] at b
  exact b

theorem eastbound.returns (h : Holly.Held x (eastbound y) (departure z)) :
    LeftEq (Twin.after x 13054 109) y ∧ (datum z).placed (Twin.after x 13054 109) := by
  have a := Shuttle.fly (d:=112) (y:=settle.load y) h
  have b := settle.land (z:=z) (y:=y) a
  rw [Twin.combine] at b
  exact b

end Rule30.MovingReel
