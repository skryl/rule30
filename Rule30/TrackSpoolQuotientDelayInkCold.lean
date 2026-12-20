import Rule30.TrackSpoolQuotientDelayInkGate

/-!
The ten cells between the parity signal and the first write slot
return every sixteen laps of the 68-tick clock. The two relevant
laps differ at just the second head cell.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread.Ink
open Order (Word)
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase
open HiddenTile.Relay (put)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def bank (i : Nat) :=
  (0x100fc75f3f64d012d6371bcc17e70368d2a2620f130f7773356650c2ee3a19cce7df0b6b92725e04118f97433b655062ce321a0c57f70469d2e27e0a120f2767316710b2fe3f18cca7c70d6a52224e00 >>> (10*(i%64)))%1024
def cycle (i : Nat) := Band.Layer (fun t => rhythm (17*(i/17%64)+t)) 10
  (bank (i/17)) (i%17)
def edge (i : Nat) := eff (cycle i)

set_option maxHeartbeats 90000000 in
theorem periodic : ∀i : Fin 1088,
    cycle i.val<1024 ∧ ∀q : Fin 4, eff q.val=rhythm i.val →
      tick (1024*q.val+cycle i.val)%1024=cycle (i.val+1) := by
  decide +kernel

theorem equal (i : Nat) : cycle (i%1088)=cycle i := by
  rw [cycle,cycle,bank,bank,show i%1088/17%64=i/17%64 by omega,show i%1088%17=i%17 by omega]

theorem steady (i : Nat) :
    cycle i<2^10 ∧ eff (cycle i)=edge i ∧
      ∀q : Fin 4,eff q.val=rhythm i → tick (2^10*q.val+cycle i)%2^10=cycle (i+1) := by
  have h := periodic ⟨i%1088,by omega⟩
  dsimp only at h
  rw [equal i,←equal (i%1088+1),show (i%1088+1)%1088=(i+1)%1088 by omega,
    equal (i+1),rhythm,LampStop.Octave.Half.clock,show i%1088%68=i%68 by omega] at h
  exact ⟨h.1,rfl,h.2⟩

def delay (b : Bool) := 14+10*b.toNat

theorem settled (m : Nat) (b : Bool) (d : m%16=0) :
    cycle (146+68*(m+delay b))=low b := by
  rw [←equal]
  cases b
  · rw [show (146+68*(m+delay false))%1088=10 by unfold delay;simp;omega]
    decide +kernel
  rw [show (146+68*(m+delay true))%1088=690 by unfold delay;simp;omega]
  decide +kernel

theorem ready (v : Code) (n : Nat) (b : Bool)
    (p : (Pace.age (align v n)+Pace.Halve.value v/2)%16=delay b%16) :
    Strip (frame (board v n) (time v n)) (-10) 10 (low b) := by
  have w : Strip (board v n) (0-↑(10:Nat)) 10 (cycle 0) := by
    have z : ∀i : Fin 10,decide (0-↑(10:Nat)+↑i.val=(-1:Int))=(cycle 0).testBit i.val :=
      by decide +kernel
    intro i l
    exact ((Pace.Halve.exterior start 164 (align v n)).1 _ (by omega)).trans (z ⟨i,l⟩)
  have g := (Band.idle (by decide) steady w (placed v n).1).1
  have e : cycle (time v n)=low b := by
    rw [time,Pace.Halve.time,(neutral v n).2,←equal,
      show (146+68*(Pace.age (align v n)+Pace.Halve.value v/2))%1088=
        (146+68*(0+delay b))%1088 by omega,equal,settled _ _ rfl]
  rw [e] at g
  exact g

end Rule30.TrackSpool.Quotient.Delay.Spread.Ink
