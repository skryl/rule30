import Rule30.CompassBellApertureSevenSoundPortLive
import Rule30.CompassSirenGate
import Rule30.ForwardLoomGlassPhysical

/-!
A 29-bit western preparation, one trigger site, unrestricted exterior.
The same four fixed ordinary sites show a full period of the Sound
oscillator. The high trigger replaces 0011 by 0010 on the return.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Packet (Has evolve)
open Plan.Packed (join pack)

def stock : Nat := 0x0f4b964b
def West (x : Row) (q : Int) := Has x (q-29) 29 stock

def panel (x : Row) (q : Int) :=
  (x (q-16),x (q-15),x (q-14),x (q-13))

def Turns (x : Row) (q : Int) :=
  ∀t<13,panel (run x t) q=beat (12+t)

def Breaks (x : Row) (q : Int) :=
  Turns x q ∧ panel (run x 13) q=(false,false,true,false)

private def read (z i : Nat) :=
  (z.testBit i,z.testBit (i+1),z.testBit (i+2),z.testBit (i+3))

private def trial (z : Bool) (t : Nat) :=
  read (evolve (join 1 29 stock z.toNat) t) (13-t)

private theorem checked :
    ∀b,(∀i : Fin 13,trial b i.val=beat (12+i.val)) ∧
      trial b 13=(false,false,true,!b) := by decide +kernel

variable {x : Row} {q : Int}

private theorem atTime (h : West x q) (t : Nat) (l : t≤13) :
    panel (run x t) q=trial (x q) t := by
  have e : Has x (q-29+↑(29:Nat)) 1 (x q).toNat := by
    intro i hi
    rw [show i=0 by omega,show q-29+↑(29:Nat)+↑(0:Nat)=q by omega]
    cases x q <;> decide
  have g := (Has.append h e).after t (m:=30-2*t) (by omega)
  rw [panel,trial,read,g (13-t) (by omega),g (13-t+1) (by omega),
    g (13-t+2) (by omega),g (13-t+3) (by omega)]
  simp only [Prod.mk.injEq]
  repeat' apply And.intro
  all_goals congr 1 <;> omega

theorem pulse (h : West x q) :
    Turns x q ∧ panel (run x 13) q=(false,false,true,!(x q)) := by
  refine ⟨fun i l=>(atTime h i (by omega)).trans ((checked _).1 ⟨i,l⟩),?_⟩
  exact (atTime h 13 (by decide)).trans (checked _).2

theorem gate (h : West x q) : Breaks x q ↔ x q=true := by
  rw [Breaks,(pulse h).2,and_iff_right (pulse h).1]
  simp

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Chorus
