import Rule30.DrumPitch

/-! Preserve the full pair of Pitch state bits. The four fifteen-turn
exits select a lamp and optionally toggle the register. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

open Two.Feedback

def bit (r q b : Bool) := b && (q==r)
def update (t q b : Bool) := xor q (b && t)

def label (s : Fin 5) : Nat := 1097+4096*Five.packet s
def feed (q b : Bool) := label (if q then 1 else 0)+2048*b.toNat
def openLabel (q b : Bool) := label ⟨q.toNat+2*b.toNat, by cases q <;> cases b <;> decide⟩
def entry (f q b : Bool) := if f then feed q b else openLabel q b
def result (r t q b : Bool) := feed (update t q b) (bit r q b)

/-- One block is three 13-tick turns. The pin is site 11 in
this register and the eight-cell packet starts at site 12. -/
def plain (n : Nat) : List Nat := List.replicate (3*n) 153202
def col (r : Bool) := if r then 2 else 4
def atLamp (r q b : Bool) : Fin 5 :=
  if r then (if q then (if b then 4 else 2) else (if b then 3 else 1))
  else (if q then (if b then 0 else 3) else (if b then 4 else 2))

def closeWord (r t : Bool) : List Nat := [
  [152104, 268076, 153202, 335486, 512740, 147385, 357246, 368919, 153519, 273147, 361555, 140436, 24232, 335262, 368609],
  [153490, 212080, 153202, 153202, 335486, 512740, 147385, 357246, 368919, 216154, 434857, 368204, 284538, 435322, 455822],
  [151769, 66314, 153202, 153202, 335486, 512740, 147385, 357246, 368919, 216154, 434857, 368204, 284538, 435322, 455822],
  [152117, 88974, 153202, 335486, 512740, 147385, 357246, 368919, 216154, 153277, 488545, 491625, 105298, 94238, 368609]][2*r.toNat+t.toNat]!

theorem size : ∀ r t, (closeWord r t).length=15 := by decide +kernel
theorem lengths (n : Nat) : (plain n).length=3*n := by simp [plain]

theorem single : safe 153202=true := by decide +kernel
theorem safePlain (n : Nat) : (plain n).all safe=true := by
  rw [List.all_eq_true];intro i l
  rw [(List.mem_replicate.mp l).2];exact single

set_option maxHeartbeats 18000000 in
theorem safeClose : ∀r t,(closeWord r t).all safe=true := by decide +kernel

theorem feedBit : ∀q b,(feed q b).testBit 11=b := by decide +kernel

theorem packet : ∀q b,(∀i : Fin 8,
    (feed q b).testBit (12+i.val)=(Two.Feedback.Five.packet (if q then 1 else 0)).testBit i.val) := by
  decide +kernel

theorem singleSite : ∀q,∀i : Fin 20,i.val≠11 →
    (feed q false).testBit i.val=(feed q true).testBit i.val := by decide +kernel

end Rule30.DrumPitch.Carry
