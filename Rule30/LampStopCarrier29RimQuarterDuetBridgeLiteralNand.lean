import Rule30.LampStopCarrier29RimQuarterDuetBridgeDouble

/-! A six-ray literal plate makes one NAND in three ticks.
At contact the two variants differ at one physical site. They show
identical trits before delivery, preserving a common continuation for
another operand. -/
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

namespace Adjust.Quarter.Duet.Bridge.Binary.Nand
open Rearm (West preload)
open Double (one)
open Rapid (bit)

def code (b : Bool) := 8+4*(!b).toNat
def history : Trace := [cold,hot,cold]
def put (b : Bool) (s : RingScan.Tape) := Rearm.prep (code b) 6 history s
def row (b d : Bool) := 4+8*(!b).toNat+64*d.toNat

theorem cells : ∀b d : Bool,
    (∀i : Fin 6,(row b d).testBit i.val=(code b).testBit (5-i.val)) ∧
    (row b d).testBit 6=d := by decide +kernel

theorem passes : ∀b d : Bool,
    (∀t : Fin 3,Double.tag (Packet.evolve (row b d) t.val)=history[t.val]'t.isLt) ∧
    (Packet.evolve (row b d) 3).testBit 0=one d b := by decide +kernel

variable {x : Row} {n : Nat} {s : RingScan.Tape} {b : Bool}

theorem prep (e : West x n=put b s) :
    Packet.Has x (1-↑(n+6:Nat)) 7 (row b (bit x n)) := by
  intro i l
  have f := cells b (bit x n)
  by_cases k : i<6
  · have z : x (-↑(n+(5-i):Nat))=put b s (5-i) := congrFun e _
    rw [show (1:Int)-↑(n+6:Nat)+↑i= -↑(n+(5-i):Nat) by omega,z,put,Rearm.prep,
      Rec.concat,if_pos (by omega)]
    exact f.1 ⟨i,k⟩
  have t : i=6 := by omega
  subst i
  rw [show (1:Int)-↑(n+6:Nat)+↑(6:Nat)=1-↑n by omega]
  exact f.2

theorem quiet (e : West x n=put b s) : Shows x (n+6) history := by
  intro t l
  have h : t<3 := l
  have w := (prep e).after (m:=2) t (by omega)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame,
    show (2:Int)-↑(n+6:Nat)+↑t=1-↑(n+6:Nat)+↑t+↑(1:Nat) by omega,
    ←w 1 (by decide),show (1:Int)-↑(n+6:Nat)+↑t=1-↑(n+6:Nat)+↑t+↑(0:Nat) by omega,
    ←w 0 (by decide)]
  exact (passes b (bit x n)).1 ⟨t,h⟩

theorem launch (e : West x n=put b s) :
    bit (frame x 3) (n+6)=one (bit x n) b ∧ West (frame x 3) (n+6)=s := by
  refine ⟨?_,Rearm.release (by omega) (quiet e) (Rearm.farther e)⟩
  have v := (prep e).after (m:=1) 3 (by decide) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at v
  exact v.symm.trans (passes _ _).2

theorem retune (e : West x n=put b s) :
    bit (Sentry.flip x (n+2)) n=bit x n ∧
    West (Sentry.flip x (n+2)) n=put (!b) s := by
  refine ⟨by rw [Rapid.bit,Rapid.bit,Sentry.flip,if_neg (by omega)],?_⟩
  funext i
  change Sentry.flip x (n+2) (-↑(n+i:Nat))=_
  have u : x (-↑(n+i:Nat))=put b s i := congrFun e i
  rw [Sentry.flip,u,put,Rearm.prep,Rec.concat]
  conv => rhs;rw [put,Rearm.prep,Rec.concat]
  by_cases h : i<6
  · simp only [if_pos h,if_pos h,
      show (-↑(n+i:Nat):Int)= -↑(n+2:Nat) ↔ i=2 by omega]
    exact (show ∀b : Bool,∀i : Fin 6,
      (if i.val=2 then !(code b).testBit i.val else (code b).testBit i.val)=
        (code (!b)).testBit i.val by decide +kernel) b ⟨i,h⟩
  rw [if_neg (by omega),if_neg h,if_neg h]

end Adjust.Quarter.Duet.Bridge.Binary.Nand
end Rule30.LampStop.Carrier29.Rim
