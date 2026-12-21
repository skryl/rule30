import Rule30.Packet
import Rule30.LampStopCarrier29RimQuarterDuetBridgeJoin

/-! Two successive NAND operations on three independent
operands. The first result appears next to the second right leg, and
the other leg is unconstrained when the first result is low. The eight
trits shown to the remaining apparatus are independent of all inputs. -/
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
set_option maxRecDepth 99000
set_option maxHeartbeats 550000000
set_option exponentiation.threshold 12000

namespace Adjust.Quarter.Duet.Bridge.Binary.Double
open Rearm (West preload)

def seed (a b c : Bool) :=
  628+1024*a.toNat+4096*b.toNat+65536*(!c).toNat
def input (x : Row) (n : Nat) (a b c : Bool) :=
  Packet.Has x (1-↑n) 17 (seed a b c)
def lead : Trace := [cold,hot,cold,hot,warm,hot,warm,hot]
def one (a b : Bool) := !(a && b)
def endAt (a b c : Bool) := one (one a b) c
def loaded (s : RingScan.Tape) := preload lead (gate false s)
def tag (u : Nat) := Growth.triple (u.testBit 1) (u.testBit 0)

theorem checked : ∀a b c : Bool,∀t : Fin 8,
    tag (Packet.evolve (seed a b c) t.val)=lead[t.val]'t.isLt := by decide +kernel

theorem triple : ∀a b c d e : Bool,
    let z := Packet.evolve (seed a b c+131072*d.toNat+262144*e.toNat) 8
    z.testBit 0=one a b ∧ z.testBit 1=(!(one a b)) ∧ z.testBit 2=(one a b && c) := by
  decide +kernel

theorem keep : ∀a b c d e : Bool,
    let z := seed a b c+131072*d.toNat+262144*e.toNat
    (∀i : Fin 17,z.testBit i.val=(seed a b c).testBit i.val) ∧
    z.testBit 17=d ∧ z.testBit 18=e := by decide +kernel

variable {x : Row} {n : Nat} {a b c : Bool} {s : RingScan.Tape}

theorem trace (g : input x n a b c) : Shows x n lead := by
  intro t l
  have h : t<8 := l
  have w := Packet.Has.after (m:=2) g t (by omega)
  have p := w 0 (by decide)
  have q := w 1 (by decide)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.frame,Ruler.frame,
    show (2:Int)-↑n+↑t=1-↑n+↑t+↑(1:Nat) by omega,←q,
    show (1:Int)-↑n+↑t=1-↑n+↑t+↑(0:Nat) by omega,←p]
  exact checked a b c ⟨t,h⟩

theorem signals (g : input x n a b c) :
    let y := frame x 8
    Rapid.bit y n=one a b ∧ y (2-↑n)=(!(one a b)) ∧ y (3-↑n)=(one a b && c) := by
  let d := x (1-↑n+↑(17:Nat))
  let e := x (1-↑n+↑(18:Nat))
  have u := keep a b c d e
  have m : Packet.Has x (1-↑n) 19 (seed a b c+131072*d.toNat+262144*e.toNat) := by
    intro i h
    by_cases k : i<17
    · exact (u.1 ⟨i,k⟩).trans (g i k)
    rcases (by omega : i=17 ∨ i=18) with l|l <;> subst i
    · exact u.2.1
    exact u.2.2
  have f := triple a b c d e
  have r := m.after (m:=3) 8 (by decide)
  dsimp only [Rapid.bit,Ruler.frame] at f ⊢
  rw [r 0 (by decide),r 1 (by decide),r 2 (by decide)] at f
  rw [show (1:Int)-↑n+↑(8:Nat)+↑(0:Nat)=1-↑n+↑(8:Nat) by omega,
      show (1:Int)-↑n+↑(8:Nat)+↑(1:Nat)=2-↑n+↑(8:Nat) by omega,
      show (1:Int)-↑n+↑(8:Nat)+↑(2:Nat)=3-↑n+↑(8:Nat) by omega] at f
  exact f

theorem mid (h : 2≤n) (g : input x n a b c) (v : West x n=loaded s) :
    let y := frame x 8
    Rapid.bit y n=one a b ∧ (one a b=true → other y n=c) ∧ West y n=gate false s := by
  obtain ⟨e,p,q⟩ := signals g
  refine ⟨e,fun z => ?_,Rearm.release h (trace g) v⟩
  rw [other,p,q,z]
  simp

theorem two (h : 2≤n) (g : input x n a b c) (v : West x n=loaded s) :
    Rapid.bit (frame x 12) (n+6)=endAt a b c ∧ West (frame x 12) (n+6)=s := by
  obtain ⟨e,p,w⟩ := mid h g v
  obtain ⟨f,r⟩ := gateStep w
  rw [←Ruler.add,e] at f
  rw [←Ruler.add] at r
  refine ⟨f.trans ?_,r⟩
  unfold endAt
  cases l : one a b
  · rfl
  rw [p l]
  simp [answer,one]

end Adjust.Quarter.Duet.Bridge.Binary.Double
end Rule30.LampStop.Carrier29.Rim
