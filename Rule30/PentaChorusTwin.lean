import Rule30.PentaChorusPrefix
import Rule30.PentaTwinUniversal

/-! For the Twin schedule, truncation can only happen during
zero-valued warmup. Every candidate after warmup uses the entire
literal input. The queue runs forever, including on the halt branch. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open Counter (Program state)
set_option Elab.async false

variable {Q : Type} [DecidableEq Q] {p : Program Q}
variable (d : Twin.Timing p) (wide : 20*d.F≤d.A) (s : Two.Config Q) (j r : Nat)

def window := budget (Twin.date d 1 j) r d.P
def sensor := installation (Twin.install d s) (Twin.date d 1 j) r false d.P

def firstSlot (s : Two.Config Q) := 2*(s.x+s.y+1)

def halted (p : Program Q) (s : Two.Config Q) (j : Nat) :=
  firstSlot s≤j ∧ Two.stopped p (state p s (j-firstSlot s))

include wide in
theorem reading : Report (sensor d s j r) (window d j r) (halted p s j) :=
  (test ..).of_iff (Twin.detected d wide s (Twin.fits _ _) j)

theorem same (v : Two.Config Q) {t : Nat} (l : t<deadline (window d j r)) :
    run (sensor d s j r) t 2=run (sensor d v j r) t 2 :=
  comparison _ _ _ _ _ _ _ l

include wide in
theorem sizeAfter (l : firstSlot s≤j) : (Twin.install d s).length≤Twin.date d 1 j := by
  let m := s.x+s.y+1
  obtain ⟨n,a⟩ := Nat.exists_eq_add_of_le (show 2*m≤j from l)
  change (Twin.scheduled d s m).length≤_
  rw [a,Twin.aligned d wide,Twin.scheduled,Twin.delay,List.length_append,List.length_replicate,
    Twin.initial_length d s _ (Twin.fits _ _)]
  apply Nat.add_le_add_left
  have f := Twin.capacity_positive m
  have b : 7≤d.A*Twin.capacity m := by
    have := Nat.mul_le_mul_right (Twin.capacity m) d.positive
    omega
  have g : 0<(4:Nat)^n := Nat.pow_pos (by decide)
  have u := Nat.mul_le_mul_left (d.A*Twin.capacity m) (show 1≤2*4^n-1 by omega)
  rw [Nat.mul_one] at u
  unfold Twin.date
  change 10*d.F*Twin.capacity m ≤ _
  omega

include wide in
theorem uncut (l : firstSlot s≤j) :
    sensor d s j r=device (Binary.source d.P) (Binary.source d.P) (Twin.install d s)
      (Twin.date d 1 j) r false (window d j r) := by
  rw [sensor,installation,List.take_of_length_le (Nat.le_succ_of_le (sizeAfter d wide s j l))]
  rfl

include wide in
theorem full (g : Column.detects (sensor d s j r)) :
    (Twin.install d s).length≤Twin.date d 1 j :=
  sizeAfter d wide s j (((reading d wide s j r).detects.mp g).1)

end Rule30.Penta.Chorus
