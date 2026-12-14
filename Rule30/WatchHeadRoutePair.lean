import Rule30.WatchHeadRouteBank
import Rule30.CheckedStrip

/-!
Two independent destinations. The AND of two free command bits selects
which of the two data records changes. An adjacent scratch bit follows
the upper record. Two further registers participate in the next read.
The finite tables are evaluated in parallel in Lean's kernel.
-/
namespace Rule30.HeadRoute.Pair
open Plan.Packed (bit update update_bit)
open Packet (evolve)

structure Data where
  a : Bool
  b : Bool
  y : Bool
  s : Bool
  z : Bool
  w : Bool
  v : Bool
  deriving DecidableEq

def Data.g (r : Data) := r.a && r.b

def advance (r : Data) : Data :=
  let q := if r.g then r.z ^^ (!r.y || r.s) else r.s
  let p := if r.g then (if r.y then !r.w else r.s && !r.z)
    else !r.w ^^ (r.s && (r.y ^^ r.z))
  ⟨r.a,r.b,r.y ^^ r.g,r.s ^^ r.g,r.z ^^ !r.g,r.w ^^ q,r.v ^^ p⟩

def cut (r : Data) :=
  (1+2*r.a.toNat+4*r.b.toNat)*2^29 + 4*r.y.toNat + 2*r.s.toNat + r.z.toNat

def word (r : Data) := 4*cut r + 2*r.w.toNat + r.v.toNat

/-- A diagnostic flip at ray −25 at tick 15. Only the portion
from ray −29 upwards is needed. -/
def flip (r : Data) := evolve (cut r) 15 ^^^ 16

def redirected (r : Data) :=
  24+cut {r with y := r.y ^^ !r.g, s := r.s ^^ !r.g, z := r.z ^^ r.g}

private def code (r : Data) :=
  r.a.toNat+2*r.b.toNat+4*r.y.toNat+8*r.s.toNat+
  16*r.z.toNat+32*r.w.toNat+64*r.v.toNat

private def flags (j : Nat) : Data :=
  ⟨j.testBit 0,j.testBit 1,j.testBit 2,j.testBit 3,j.testBit 4,j.testBit 5,j.testBit 6⟩

private theorem decode (r : Data) : code r<128 ∧ flags (code r)=r := by
  obtain ⟨a,b,y,s,z,w,v⟩ := r
  decide +revert +kernel

private def sample (f : Data → Nat) :=
  CheckedStrip.snapshot 128 (fun j k => (f (flags j)).testBit k) 35

private theorem source (f : Data → Nat) (h : ∀ r, f r<2^35) (r : Data) (i : Nat) :
    bit 128 (sample f) i (code r)=(f r).testBit i := by
  rw [sample,CheckedStrip.get (decode r).1,(decode r).2]
  by_cases a : i<35
  · simp [a]
  have k := Nat.lt_of_lt_of_le (h r) (Nat.pow_le_pow_right (by decide) (show 35≤i by omega))
  simp [a,Nat.testBit_lt_two_pow k]

private theorem lane {j y z : Nat} (p : ∀ i, bit 128 y i j=z.testBit i) (n k : Nat) :
    bit 128 (CheckedStrip.evolve 128 y n) k j=(evolve z n).testBit k := by
  induction n generalizing y z with
  | zero => exact p k
  | succ n ih =>
    rw [CheckedStrip.evolve,evolve]
    apply ih
    intro i
    rw [update_bit,p,p,p]
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,localRule]
    rw [Nat.add_comm 1,Nat.add_comm (2*1)]

private theorem parallel {f g : Data → Nat} {n : Nat}
    (h : ∀ r, f r<2^35) (v : ∀ r, g r<2^35)
    (check : CheckedStrip.evolve 128 (sample f) n=sample g) (r : Data) :
    evolve (f r) n=g r := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [←lane (source f h r) n k,check,source g v]

theorem word_size (r : Data) : word r<2^34 := by
  obtain ⟨a,b,y,s,z,w,v⟩ := r
  decide +revert +kernel

private theorem size35 (r : Data) : word r<2^35 :=
  Nat.lt_trans (word_size r) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem check :
    CheckedStrip.evolve 128 (sample word) 2048=sample (fun r => word (advance r)) := by
  decide +kernel

theorem transition (r : Data) : evolve (word r) 2048=word (advance r) :=
  parallel size35 (fun _ => size35 _) check r

private theorem flip_size (r : Data) : flip r<2^35 := by
  obtain ⟨a,b,y,s,z,w,v⟩ := r
  decide +revert +kernel

private theorem end_size (r : Data) : redirected r<2^35 := by
  obtain ⟨a,b,y,s,z,w,v⟩ := r
  decide +revert +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem check_flip :
    CheckedStrip.evolve 128 (sample flip) 2033=sample redirected := by
  decide +kernel

theorem flipped (r : Data) : evolve (flip r) 2033=redirected r :=
  parallel flip_size end_size check_flip r

/-- Contribution from the upper seven registers to the eighth.
This is a one-sweep table. It simplifies after the next sweep. -/
def emit (r : Data) : Bool :=
  if r.g then
    if r.y then
      if r.s then r.z && !r.w else r.v ^^ (!r.z && !r.w)
    else
      if r.s then r.v ^^ (r.z && !r.w) else !r.w ^^ r.z
  else
    if r.y then
      if r.s then r.v else r.z || r.w
    else
      if r.s then !r.z || r.w else r.z ^^ r.v

def extended (u : Bool) (s : Data) := 2*word s+u.toNat

private theorem size_ext (u : Bool) (s : Data) : extended u s<2^35 := by
  have := word_size s
  cases u <;> simp only [extended,Bool.toNat_false,Bool.toNat_true] <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem check_ext : ∀ u : Bool, CheckedStrip.evolve 128 (sample (extended u)) 2048=
    sample (fun r => extended (u ^^ emit r) (advance r)) := by
  decide +kernel

theorem transition_ext (u : Bool) (r : Data) :
    evolve (extended u r) 2048=extended (u ^^ emit r) (advance r) :=
  parallel (size_ext u) (fun _ => size_ext _ _) (check_ext u) r

end Rule30.HeadRoute.Pair
