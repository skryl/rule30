import Rule30.CyclicScanShuttlePort

/-! A seven-tick conversion preserves all three signatures and a ten-tick
conversion puts them back on the same Trio data lanes after an adjustable
eastbound return. Nothing in either control word depends on the packet. -/
namespace Rule30.CyclicScan.Shuttle
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins preserve readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
open HiddenTile.Holly.Home
set_option Elab.async false

def up : Op := ⟨7,13,308,7⟩
def down : Op := ⟨10,19,340731,10⟩

def phase (z : Bits) : Holly.Phase := if z.1 then 1 else if z.2 then 2 else 4
def returned (z : Bits) := (z.1,z.1 || z.2)
def position (z : Bits) := Nine.arrive (phase z)

theorem upSafe : up.Safe := Twin.protectedOp (by decide) (by decide) (by decide +kernel)
theorem downSafe : down.Safe := Twin.protectedOp (by decide) (by decide) (by decide +kernel)

theorem upTest : ∀a b : Bool,
    Holly.width (phase (a,b))+2*7≤13+(Trip.width (a,b)+3) ∧
    ∀j : Fin 8, Relay.test up (Trip.width (a,b)) (Holly.width (phase (a,b)))
      (Trip.word (a,b)) (Holly.data (phase (a,b))) j.val=true := by decide +kernel

theorem downTest : ∀a b : Bool,
    11+2*10≤19+(Holly.width (position (a,b))+4) ∧
    ∀j : Fin 16, Relay.test down (Holly.width (position (a,b))) 11
      (Holly.data (position (a,b))) (Trio.stored a (a || b) true) j.val=true := by decide +kernel

variable {x y : Row} {z : Bits}

theorem Port.launch (h : Port x (up.load y) z) :
    Holly.Held (after x 7 (-6)) y (phase z) := by
  obtain ⟨l,g⟩ := readied upSafe h.western
  rw [show after x 7 (-6)=up.turn x from (Twin.turn up x (-6) (by decide)).symm]
  obtain ⟨f,w⟩ := upTest z.1 z.2
  exact ⟨g,Relay.act (k:=3) l h.header f w⟩

theorem recover (h : Holly.Held x (down.load y) (position z)) :
    Twin.Station (after x 10 (-9)) y (returned z) := by
  obtain ⟨l,g⟩ := readied downSafe h.base
  rw [show after x 10 (-9)=down.turn x from (Twin.turn down x (-9) (by decide)).symm]
  obtain ⟨f,w⟩ := downTest z.1 z.2
  exact ⟨g,Relay.act (k:=4) l h.word f w⟩

def span (d : Nat) := 1001+d
def travel (d : Nat) := 1912+10*span d
def flight (d : Nat) := Nine.issue false (span d)

theorem fly {d : Nat} {i : Holly.Phase} (h : Holly.Held x (flight d y) i) :
    Holly.Held (after x (travel d) d) y (Nine.arrive i) := by
  have g : Nine.Flight false x (span d) i y := ⟨by unfold span;omega,h⟩
  have a := g.read
  rw [show (Nine.landing false).length=5 by rfl,
    show 1847+10*span d+13*5=travel d by unfold travel;omega,
    show (span d:Int)-971-6*↑(5:Nat)=d by unfold span;omega] at a
  exact a

def wire (d : Nat) (y : Row) := up.load (flight d (down.load y))

theorem Port.next {d : Nat} (h : Port x (wire d y) z) :
    Twin.Station (after x (17+travel d) (↑d-15)) y (returned z) := by
  have a := recover (z:=z) (fly (d:=d) (y:=down.load y) (i:=phase z)
    (Port.launch (y:=flight d (down.load y)) h))
  rwa [Twin.combine,Twin.combine,show 7+(travel d+10)=17+travel d by omega,
    show (-6:Int)+(↑d+ -9)=↑d-15 by omega] at a

end Rule30.CyclicScan.Shuttle
