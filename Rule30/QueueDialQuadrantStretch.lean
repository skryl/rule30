import Rule30.QueueDialBearingResult

/-! A quadratic change of launch age fixes one angular phase and preserves every dyadic band test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Bearing (seed code clock pin bias wait ray level)


def grow (a : Nat) := 1001*a+8008*(a*a)
def factor (a d : Nat) := 1001+8008*(2*a+d)

theorem difference (a d : Nat) : grow (a+d)=grow a+d*factor a d := by
  simp only [grow,factor,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  rw [Nat.mul_comm a d,Nat.mul_left_comm d 8008,Nat.mul_left_comm d 8008,
    Nat.mul_left_comm d 2,Nat.mul_comm d 1001]
  omega

theorem angular (a : Nat) : grow a%143=0 := by unfold grow;omega

theorem factorOdd (a d : Nat) : factor a d%2=1 := by unfold factor;omega

private theorem cancel (b : Nat) (g : b%2=1) (j d : Nat) (h : 2^j∣d*b) : 2^j∣d := by
  induction j generalizing d with
  | zero => rw [Nat.pow_zero];exact Nat.one_dvd _
  | succ j ih =>
    rw [Nat.pow_succ'] at h ⊢
    have y := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right ..) h)
    rw [Nat.mul_mod,g,Nat.mul_one,Nat.mod_mod] at y
    obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero y
    rw [Nat.mul_assoc] at h
    exact Nat.mul_dvd_mul_left _ (ih m (Nat.dvd_of_mul_dvd_mul_left (by decide) h))

private theorem apart (a d j : Nat) (h : grow (a+d)%2^j=grow a%2^j) :
    (a+d)%2^j=a%2^j := by
  rw [difference] at h
  have y := Nat.mod_add_div (grow a+d*factor a d) (2^j)
  have z := Nat.mod_add_div (grow a) (2^j)
  have e : 2^j∣d*factor a d := by
    refine ⟨(grow a+d*factor a d)/2^j-grow a/2^j,?_⟩
    rw [Nat.mul_sub]
    omega
  obtain ⟨k,f⟩ := cancel _ (factorOdd a d) j d e
  rw [f,Nat.add_mul_mod_self_left]

theorem faithful (a b j : Nat) (h : grow a%2^j=grow b%2^j) : a%2^j=b%2^j := by
  rcases Nat.le_total b a with l|l
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    exact apart _ _ _ h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (apart _ _ _ h.symm).symm

theorem extra (a : Nat) : grow a=a+8*(a*(125+1001*a)) := by
  rw [grow,Nat.mul_add a 125,Nat.mul_left_comm a 1001,Nat.mul_comm a 125];omega

theorem large (a d : Nat) : 8008*a≤factor a d := by unfold factor;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Quadrant
