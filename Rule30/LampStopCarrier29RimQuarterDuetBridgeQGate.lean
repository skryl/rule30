import Rule30.LampStopCarrier29RimQuarterDuetBridgeRings
import Rule30.LampStopCarrier29RimQuarterDuetBridgeDouble

/-! A four-ray NAND receives every test of a physical
counter. Both operands of the stock return after one 29-tick quiet
round. Neither the input length nor the appointment needs rescaling. -/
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
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Rings.Q
open Rearm (West)
open Binary.Double (one)
open Rapid (bit)

def code (b : Bool) := if b then 14 else 13
def packet (b d : Bool) := (if b then 7 else 11)+16*d.toNat
def lead : Trace := [hot,cold]
def load (b : Bool) (s : RingScan.Tape) := Rearm.prep (code b) 4 lead s

theorem cells : ∀b d : Bool,
    (∀i : Fin 4,(packet b d).testBit i.val=(code b).testBit (3-i.val)) ∧
    (packet b d).testBit 4=d := by decide +kernel

theorem update : ∀b d : Bool,
    (∀t : Fin 2,Binary.Double.tag (Packet.evolve (packet b d) t.val)=lead[t.val]'t.isLt) ∧
    (Packet.evolve (packet b d) 2).testBit 0=one d b := by decide +kernel

theorem idle : ∀b : Bool,∀i : Fin 4,
    (advance beat29 (code b)).testBit i.val=(code b).testBit i.val := by decide +kernel

variable {x : Row} {n r j : Nat} {s : RingScan.Tape} {b : Bool}

theorem source (e : West x n=load b s) : Strip x n 4 (code b) := by
  intro i h
  rw [e,load,Rearm.prep,Rec.concat,if_pos h]

theorem prep (e : Strip x n 4 (code b)) :
    Packet.Has x (1-↑(n+4:Nat)) 5 (packet b (bit x n)) := by
  intro i h
  have f := cells b (bit x n)
  by_cases k : i<4
  · have z : x (-↑(n+(3-i):Nat))=(code b).testBit (3-i) := e _ (by omega)
    rw [show (1:Int)-↑(n+4:Nat)+↑i= -↑(n+(3-i):Nat) by omega,z]
    exact f.1 ⟨i,k⟩
  have t : i=4 := by omega
  subst i
  rw [show (1:Int)-↑(n+4:Nat)+↑(4:Nat)=1-↑n by omega]
  exact f.2

theorem act (e : Strip x n 4 (code b)) :
    Shows x (n+4) lead ∧ bit (frame x 2) (n+4)=one (bit x n) b := by
  have f := prep e
  constructor
  · intro t l
    have h : t<2 := l
    have w := f.after (m:=2) t (by omega)
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame,
      show (2:Int)-↑(n+4:Nat)+↑t=1-↑(n+4:Nat)+↑t+↑(1:Nat) by omega,
      ←w 1 (by decide),show (1:Int)-↑(n+4:Nat)+↑t=1-↑(n+4:Nat)+↑t+↑(0:Nat) by omega,
      ←w 0 (by decide)]
    exact (update b (bit x n)).1 ⟨t,h⟩
  have v := f.after (m:=1) 2 (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at v
  exact v.symm.trans (update _ _).2

theorem launch (e : West x n=load b s) :
    bit (frame x 2) (n+4)=one (bit x n) b ∧ West (frame x 2) (n+4)=s := by
  have z := act (source e)
  exact ⟨z.2,Rearm.release (by omega) z.1 (Rearm.farther e)⟩

theorem periodic (a : Arrival x n 0 (29*r)) (e : Strip x n 4 (code b)) (l : j≤r) :
    Strip (frame x (29*j)) n 4 (code b) ∧
    bit (frame x (29*j)) n=decide (j=r) ∧
    bit (frame x (29*j+2)) (n+4)=one (decide (j=r)) b := by
  have f := e.wait (idle b) a l
  have z : bit (frame x (29*j)) n=decide (j=r) := Rearm.pulse_first a _ l
  rw [Ruler.add x (29*j) 2]
  exact ⟨f,z,(act f).2.trans (congrArg (fun d => one d b) z)⟩

theorem all (g : Rearm.Machine x n r (load b s)) :
    ∀j≤r, bit (frame x (29*j+2)) (n+4)=(!(decide (j=r) && b)) :=
  fun _ l => (periodic g.live (source g.west) l).2.2

end Adjust.Quarter.Duet.Bridge.Rings.Q
end Rule30.LampStop.Carrier29.Rim
