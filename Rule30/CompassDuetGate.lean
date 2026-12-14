import Rule30.CompassRadixEncoding

/-!
At zero a physically different header selects the function of a
single cell at the same date. Calibration is omitted only there.
The two possibilities are a peer reading and an XOR reading.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet

open Ruler (frame)

abbrev Panel := Radix.Panel

namespace Panel
variable (q : Panel)

def mode := q.lane 0 1
def raw (x : Row) := frame x (q.P*7) (q.tap 2)

theorem fast (v : q.mode=false) (x : Row) : q.raw x=q.test x 0 := by
  unfold mode at v
  rw [raw,Sweep.Panel.test,Sweep.Panel.sample,Sweep.Panel.shift,v];rfl

theorem slow (v : q.mode=true) {n : Nat} :
    q.raw (q.row n)=q.peer (q.row n) 0 := by
  unfold mode at v
  have a : q.sample 0 1=q.P*7+q.P*(2^2*2) := by
    rw [Sweep.Panel.sample,Sweep.Panel.shift,v,←Nat.mul_add];rfl
  rw [Sweep.Panel.peer,a,Chime.Panel.row,raw,←Nat.mul_add,Chime.Panel.offset,
    Chime.Panel.offset,←Nat.add_assoc,q.stride]
  simp

end Panel
end Rule30.Rotor.Front.Pair.Compass.Duet
