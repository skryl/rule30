import Rule30.TrackPointerReturn

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

def trips (v : Word) := body v/2-2

theorem schedule (v : Word) (l : v≠[]) : body v=4+2*trips v := by
  have b : 4≤body v := by
    obtain ⟨d,w,rfl⟩ := List.exists_cons_of_ne_nil l
    rw [Queue.body];omega
  have := Queue.twice v
  unfold trips;omega

variable {u : Word} (h : u≠[]) {a c r i : Nat}

include h in
/-- At record age R, the mirror is created at absolute age 3R.
The decision wave reaches it after 3R ticks plus the decision time.
All further travel is by unit-speed particles. -/
theorem timing (w : Word) (l : w≠[]) (p : 2^i<2*(epoch u+a)) (q : epoch u+a≤2^i)
    (f : epoch u+r=2^i) (e : r=a ∨ c≤r) (b : c<r+2^i) :
    Timer (reading u) (trips w) a c (c+2^i*body w) := by
  have d := Nat.two_pow_pos i
  have j := junction (show r<r+2^i by omega)
  rw [Nat.add_sub_cancel_left] at j
  refine ⟨r,r+2^i,_,_,_,nextRecord h p q f,e,twice h f,b,j,visit (by omega),?_⟩
  have z : c+2^i*body w=c+4*2^i+2^i*(2*trips w) := by
    conv => lhs;rw [schedule w l,Nat.mul_add,Nat.mul_comm _ 4]
    omega
  rw [z]
  exact roundTrips _ _ _

theorem reserve (j : Nat) (v : Word) (l : v≠[]) :
    launch (j+3) v + 2*2^j < 2^(limit (j+3) v) := by
  obtain ⟨d,w,rfl⟩ := List.exists_cons_of_ne_nil l
  have z := strict (j+3) d w
  rw [Queue.formula,Queue.limit,Nat.pow_add 2 (j+3)] at z ⊢
  have p := Nat.lt_of_mul_lt_mul_left z
  have y := Nat.mul_le_mul_left (2^(j+3)) p
  rw [Nat.mul_succ] at y
  have := Nat.two_pow_pos j
  have : 2^(j+3)=2^j*8 := by rw [Nat.pow_add]
  omega

end Rule30.TrackPointer
