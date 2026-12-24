import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitRow
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainShared

/-! The physical debit, guard and variable count readings of every finite chain now have counterparts on a single row. Neither the input bound nor the chain depth enters their sample coordinates. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

variable {f : Tape → Tape} {n B i j r k : Nat}

def tick (r : Nat) := 780+14865*r
def site (r : Nat) : Int := 68-6931*↑r

def debit (y : Row) (r : Nat) := Rule30.run y (tick r) (site r)
def guard (y : Row) (r : Nat) := Rule30.run y (tick r+16) (site r+15)

def when (r z : Nat) := 780+14850*r+15*z
def whereAt (r z : Nat) : Int := 68-6946*↑r+15*↑z
def count (y : Row) (r z : Nat) := Rule30.run y (when r z) (whereAt r z)
def marker (y : Row) (r z : Nat) := Rule30.run y (when r z+5) (whereAt r z+6)

theorem paid (p : Supports f n B i j) (h : r<k) :
    debit (launch f n B j) r=debitAt (row f n k) B k r := by
  have g := transfer p r k (tick r) 1119 h (by decide)
  rw [show (↑(tick r):Int)+407-21796*↑r-↑(1119:Nat)=site r by unfold site tick;omega,
    show age r+(15*B+tick r)=808+15*base B r by unfold age tick base;omega] at g
  exact g

theorem guarded (p : Supports f n B i j) (h : r<k) :
    guard (launch f n B j) r=guardAt (row f n k) B k r := by
  have g := transfer p r k (tick r+16) 1120 h (by decide)
  rw [show (↑(tick r+16:Nat):Int)+407-21796*↑r-↑(1120:Nat)=site r+15 by unfold site tick;omega,
    show age r+(15*B+(tick r+16))=824+15*base B r by unfold age tick base;omega] at g
  exact g

theorem counted (p : Supports f n B i j) (h : r<k) (z : Nat) :
    count (launch f n B j) r z=countAt (row f n k) B k r z := by
  have g := transfer p r k (when r z) 1119 h (by decide)
  rw [show (↑(when r z):Int)+407-21796*↑r-↑(1119:Nat)=whereAt r z by unfold whereAt when;omega,
    show age r+(15*B+when r z)=808+15*level B r+15*z by unfold age when level;omega] at g
  exact g

theorem marked (p : Supports f n B i j) (h : r<k) (z : Nat) :
    marker (launch f n B j) r z=markAt (row f n k) B k r z := by
  have g := transfer p r k (when r z+5) 1118 h (by decide)
  rw [show (↑(when r z+5:Nat):Int)+407-21796*↑r-↑(1118:Nat)=whereAt r z+6 by unfold whereAt when;omega,
    show age r+(15*B+(when r z+5))=808+15*level B r+15*z+5 by unfold age when level;omega] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
