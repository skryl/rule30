import Rule30.DrumPitchCarry

/-! Store a pending lamp in one extra cell three sites west of the low input pin. The bit persists while the carry stays visible at every waiting boundary. -/
namespace Rule30.DrumPitch.Carry.Shadow
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Two.Feedback

abbrev Mark := Fin 3

def mark (q b : Bool) : Mark := if b then 2 else if q then 1 else 0
def dueQ (y : Bool) (s : Mark) := if s=2 then y else decide (s=1)
def high (s : Mark) := decide (s=2)
def capture (r t q b : Bool) := mark (update t q b) (bit r q b)
def target (r t : Bool) := xor r t
def token (y : Bool) (s : Mark) :=
  1605+256*(high s).toNat+4096*Five.packet (Penta.Tern.phase (dueQ y s))
def middle (s : Mark) := label (if s=2 then 1 else if s=1 then 4 else 0)
def send (y : Bool) (s : Mark) := feed (dueQ y s) (high s)
def exit (d y : Bool) (s : Mark) := if d then send y s else token y s

def enter (r t : Bool) : List Nat := [
  [153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 152106, 473004, 152115, 279486, 153202, 153202, 153202, 335486, 512740, 147385, 332498, 388194, 83607, 90029, 419115, 309085, 424803, 403033, 279114, 398379],
  [153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 152112, 512751, 153202, 151769, 282710, 153202, 153202, 153202, 335486, 512740, 147385, 357246, 368919, 216154, 434857, 368204, 142561, 86388, 269595, 126258],
  [153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 152112, 126554, 153202, 153203, 351615, 153202, 153202, 153202, 335486, 512740, 147385, 357246, 368919, 216154, 434857, 368204, 142561, 86388, 269595, 126258],
  [153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153202, 153193, 170038, 153202, 153202, 153202, 335486, 512740, 147385, 332498, 388194, 83607, 90029, 419115, 309085, 424803, 403033, 279114, 398379]][2*r.toNat+t.toNat]!

def deck (d y : Bool) : List Nat := [
  [152106, 473004, 153202, 153202, 153202, 335486, 512740, 147385, 332484, 368760, 308984, 427192, 440053, 391594, 63576],
  [152950, 382448, 153202, 335486, 512740, 147385, 357246, 368919, 216154, 434857, 368204, 142561, 86388, 269595, 126258],
  [153202, 153210, 316044, 153202, 153202, 153202, 335486, 512740, 147385, 357246, 368919, 482120, 82071, 147221, 368609],
  [153202, 152109, 281423, 153202, 153202, 153202, 335486, 512740, 147385, 357246, 368919, 216154, 55581, 383037, 455822]][2*d.toNat+y.toNat]!

theorem sizeEnter : ∀r t,(enter r t).length=30 := by decide +kernel
theorem sizeDeck : ∀d y,(deck d y).length=15 := by decide +kernel
set_option maxHeartbeats 30000000 in
theorem guardEnter : ∀r t,(enter r t).all safe=true := by decide +kernel
set_option maxHeartbeats 30000000 in
theorem guardDeck : ∀d y,(deck d y).all safe=true := by decide +kernel

theorem stored : ∀r t q b,
    dueQ (target r t) (capture r t q b)=update t q b ∧
    high (capture r t q b)=bit r q b := by decide +kernel

theorem cells : ∀y s,(token y s).testBit 8=high s ∧ (token y s).testBit 11=false ∧
    (∀i : Fin 8,(token y s).testBit (12+i.val)=
      (Five.packet (Penta.Tern.phase (dueQ y s))).testBit i.val) := by decide +kernel

theorem independent : ∀y c,∀i : Fin 20,i.val≠8 →
    (token y (mark y c)).testBit i.val=(token y (mark y (!c))).testBit i.val := by decide +kernel

end Rule30.DrumPitch.Carry.Shadow
