import Rule30.LampStopBorrowToggleContactOctetFieldRollNextQuiet

/-!
The detector at contact has the exact same operation as its
ten-site predecessor. The common silent continuation starts
with one of two fixed 224-bit words, chosen by the public delay.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
open Rule30.LampStop.Borrow.Toggle
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def tail := 0x279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74e0f159
def top (c : Bool) := Plan.Packed.join 1 12 (if c then 0x737 else 0x679) tail

variable {v w : Row} {p : Data} {t : Nat}

theorem endPhase (w : Row) (c x y : Bool) (k : Nat) :
    Rule30.run (passage w c k x y) (date c k)=shift (phase w false x y (count c k)) (-3) := by
  rw [passage,transport,show anchor c k-↑(date c k)= -3 by unfold anchor;omega]
  rfl

private theorem fixed (h : Ready v) :
    shift v (-3) 44=false ∧ Has (shift v (-3)) 61 7 0x68 ∧ Has (shift v (-3)) 81 16 0x3ba7 := by
  refine ⟨?_,?_,?_⟩
  · rw [shift,h _ (by decide)]
    rfl
  · intro i l
    rw [shift,h _ (by omega)]
    exact (by decide +kernel : ∀i : Fin 7,
      (0x68:Nat).testBit i.val=Endless.stock (61+↑i.val+(-3))) ⟨i,l⟩
  intro i l
  rw [shift,h _ (by omega)]
  exact (by decide +kernel : ∀i : Fin 16,
    (0x3ba7:Nat).testBit i.val=Endless.stock (81+↑i.val+(-3))) ⟨i,l⟩

theorem arrives (h : Prepared w) (c x y : Bool) (k : Nat) :
    alarm (Rule30.run (passage w c k x y) (date c k)) ↔ pick c x y=false := by
  rw [alarm,or_iff_left (dark _ _ _ _ _ (Nat.le_refl _)),endPhase,gate,
    and_iff_left (fixed (atPhase w false x y (count c k)).1),shifted]
  change (frame (board w false true x y) (date c k) (-3)=false ∧
    Marker (frame (board w false true x y) (time (count c k))) 0) ↔ _
  rw [report h,and_iff_left (contact _ _ _ _ _)]

theorem launch (h : Prepared w) (c : Bool) (k : Nat) :
    Has (Rule30.run (passage w c k c c) (date c k)) 0 224 (top c) := by
  rw [endPhase]
  have g := atPhase w false c c (count c k)
  obtain ⟨a,b⟩ := g
  rw [h.input,show ((rail c c).run (count c k)).bits=(if c then 0x737 else 0x679) by
    rw [count,Nat.add_assoc,Data.mod4];cases c <;> decide +kernel] at b
  apply Has.append (n:=12) (m:=212)
  · intro i l
    rw [shift,show (0:Int)+↑i+(-3)= -3+↑i by omega]
    exact b i l
  intro i l
  rw [shift,a _ (by omega),show (0:Int)+↑(12:Nat)+↑i+(-3)=9+↑i by omega]
  exact (by decide +kernel : ∀i : Fin 212,tail.testBit i.val=Endless.stock (9+↑i.val)) ⟨i,l⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll.After
