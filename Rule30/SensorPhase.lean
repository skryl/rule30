import Rule30.SensorEncoding
namespace Rule30.Sensor
open Motion ReturnMemory
open FastReturn (rail Agree)

def pattern (a : Bool) : Nat := if a then
    0xc91956757152d7a50f66174d1e6c72b3ab51d99c5e33824da0a8f0e42d93c871571019ba9fca3403eddb82c49d3070a6
  else
    0xc91956757152d7a50f65ce5a4cc8c7a233f939c4879082aa44b0278abbcb623d63fb060bba6a00b3eddb82c49d3070a6

def approx : Tape := code (place (fun _ => false) pad) expose


variable {u v : Tape} {k n : Nat}

private theorem leave (h : Agree u v (k+1)) (n : Nat) :
    Agree (departing u n) (departing v n) (k+1+9*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have g : Agree (skip (departing u n)) (skip (departing v n)) (k+9*n) := by
      intro i hi
      exact ih _ (by omega : i+1<k+1+9*n)
    rw [show k+1+9*(n+1)=k+9*n+10 by omega]
    exact g.code_of forward

private theorem pushed (h : Agree u v k) (ops : List Fork.Op) :
    Agree (Fork.load u ops) (Fork.load v ops) (k+ops.length) := by
  induction ops with
  | nil => exact h
  | cons o ops ih =>
    rw [List.length_cons,←Nat.add_assoc]
    cases o with
    | tick a b => exact ih.code_of [(a,b)]
    | take b => exact ih.place_of [b]

private theorem initial (a : Bool) : Agree (wire a) approx 18 := by
  rw [←fixed a]
  have h : Agree (code (Fork.tape (move a (wire a))) readout) (fun _ => false) 0 :=
    by intro i hi;omega
  exact (h.place_of pad).code_of expose


private def po (x : Nat) : Tape := fun i => x.testBit i

private theorem via {u v w : Tape} {k : Nat} (h : Agree u v k)
    (e : ∀ i : Fin k, v i.val=w i.val) : Agree u w k := fun i hi =>
  (h i hi).trans (e ⟨i,hi⟩)

set_option maxRecDepth 60000
set_option maxHeartbeats 20000000


private theorem seg0 (a : Bool) :
    Agree (departing (wire a) 4) (po 0x3f83d0ba68f363) 54 := by
  apply via (leave (k:=17) (initial a) 4)
  decide +kernel

private theorem seg1 (a : Bool) :
    Agree (departing (wire a) 8) (po 0x162dc96bd287b30ba68f363) 90 := by
  apply via (leave (k:=53) (seg0 a) 4)
  decide +kernel

private theorem seg2 (a : Bool) :
    Agree (departing (wire a) 12) (po 0x1e640c72b3ab8a96bd287b30ba68f363) 126 := by
  apply via (leave (k:=89) (seg1 a) 4)
  decide +kernel

private theorem seg3 (a : Bool) :
    Agree (departing (wire a) 16) (po 0x2dd1d66174d1e6c72b3ab8a96bd287b30ba68f363) 162 := by
  apply via (leave (k:=125) (seg2 a) 4)
  decide +kernel

private theorem seg4 (a : Bool) :
    Agree (departing (wire a) 20) (po 0x3a295152d7a50f66174d1e6c72b3ab8a96bd287b30ba68f363) 198 := by
  apply via (leave (k:=161) (seg3 a) 4)
  decide +kernel

private theorem seg5 (a : Bool) :
    Agree (departing (wire a) 24) (po 0x32a6dcd8e56757152d7a50f66174d1e6c72b3ab8a96bd287b30ba68f363) 234 := by
  apply via (leave (k:=197) (seg4 a) 4)
  decide +kernel

private theorem seg6 (a : Bool) :
    Agree (departing (wire a) 28) (po 0x3cd981ecc2e9a3cd8e56757152d7a50f66174d1e6c72b3ab8a96bd287b30ba68f363) 270 := by
  apply via (leave (k:=233) (seg5 a) 4)
  decide +kernel

private theorem seg7 (a : Bool) :
    Agree (departing (wire a) 32) (po 0x355acae2a5af4a1ecc2e9a3cd8e56757152d7a50f66174d1e6c72b3ab8a96bd287b30ba68f363) 306 := by
  apply via (leave (k:=269) (seg6 a) 4)
  decide +kernel

private def middle (a : Bool) := po (if a then 0x564568f363959d5c54b5e943d985d3479b1caceae2a5af4a1ecb9a6b18244fb1f049d5f9b3364795b6cc9e901 else 0x564568f363959d5c54b5e943d985d3479b1caceae3138284201cdb96b5aae33d242e9151826b6105b6cc9e901)

private theorem part (a : Bool) : Agree (Fork.tape (move a (wire a))) (middle a) 357 := by
  let g := Reflect.Gate.test a
  have h := seg7 a
  have m := (((h.place_of g.rear).code_of g.script).place_of g.front)
  have q := (m.code_of FastReturn.glide).place_of FastReturn.shoulder
  apply via (pushed q Fork.script)
  dsimp only [g]
  cases a <;> decide +kernel

private theorem corr (a : Bool) :
    Agree (receiver (Fork.tape (move a (wire a)))) (po (pattern a)) 385 := by
  have q := (part a).code_of readout
  apply via (q.place_of pad)
  cases a <;> decide +kernel

theorem band (a : Bool) (i : Nat) (hi : i<380) :
    receiver (Fork.tape (move a (wire a))) i=(pattern a).testBit i :=
  corr a i (by omega)

def Phase (x : Row) (a : Bool) := ∀ i : Nat, i<380 → x (-↑i)=(pattern a).testBit i

theorem Ready.phase {x : Row} {a b : Bool} (h : Ready x a b) : Phase (run x 6) a := by
  have p := exposed h.control h.data
  intro i hi
  rw [←Int.zero_sub,p,band a i hi]

theorem Ready.sync {x : Row} {a b : Bool} (h : Ready x a b) (n : Nat) :
    Phase (run x (373*n+6)) a := by
  obtain ⟨_,g⟩ := h.revisit n
  rw [run_add]
  exact g.phase

end Rule30.Sensor
