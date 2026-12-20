import Rule30.TrackSpoolDuoTwinRun

/-! The one fixed eight-rule Twin source. Every encoded
interpreter starts on a decrement. Its first transition is
nonhalting even when the supplied simulated program halts. -/
namespace Rule30.TrackSpool.Duo.Twins.Fixed
open DoubleRelay.Bobbin Track
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

def four : Fin Universal.size := ⟨4,by rw [Universal.size_eq];decide⟩
def two : Fin Universal.size := ⟨2,by rw [Universal.size_eq];decide⟩

theorem entry : Universal.program Universal.entry=.decX four two := by decide +kernel
theorem active : Universal.program four≠.halt := by decide +kernel

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

def start := Universal.initial p s
def frame := Twin.compact (start p s)
def board := Twins.row Universal.program (frame p s)
def display := Twins.tape Universal.program (frame p s)

theorem positive : 0<Universal.number p s := by
  unfold Universal.number Universal.pack
  repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | decide

theorem first :
    Two.step Universal.program (start p s)=⟨four,Universal.number p s-1,0⟩ := by
  change Two.step _ ⟨Universal.entry,Universal.number p s,0⟩=_
  simp only [Two.step,entry,if_neg (Nat.ne_of_gt (positive p s))]

theorem length : Twin.duration Universal.program (start p s)=2 := by
  change (if Twin.mode (Universal.program Universal.entry)=.prefix then 2 else 1)=2
  rw [entry];rfl

theorem instruction :
    let P := Twin.Fixed.P
    let f := display p s
    let y := CTS.initial Twin.Fixed.program (Twin.Fixed.seed p s)
    let v := Twin.advance Universal.program (frame p s)
    iterateSource CTS.next y (pops P f 2)=Switch.source P (f 2) ∧
    Forecast.Front (Twin.symbols Universal.size) (Twin.controller Universal.program) v (f 2) ∧
    Twin.read v=some ⟨four,Universal.number p s-1,0⟩ ∧
    (∀t,¬detector.fires (run (board p s) t)) ∧
    (Halts CTS.next CTS.halted y ↔ Halts (Two.step p) (Two.stopped p) s) := by
  obtain ⟨a,b,c,_,d,_,g⟩ := runOne Universal.program (start p s) (Twin.loaded _)
    (Universal.active p s)
  rw [length p s] at b c
  rw [a] at b
  rw [first p s] at d
  refine ⟨b,c,d,?_,Twin.Fixed.correct p s⟩
  intro t h
  have k := ((g t).mp h).2
  rw [first p s] at k
  exact active k

end Rule30.TrackSpool.Duo.Twins.Fixed
