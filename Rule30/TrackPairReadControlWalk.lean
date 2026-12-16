import Rule30.TrackPairReadControlResult

/-! A path of velocity 0, 1 or 2 for the right-shift control.
Only the appointment in each nonempty excursion has velocity one
on a ray which can carry a high. -/
namespace Rule30.TrackPairRead.Control.Walk
open Rotor.Front.Pair.Compass
open Queue (stop)
open Four (stride)
set_option Elab.async false
set_option maxHeartbeats 1800000

def unit (p : CTS.Program) (e : Nat) := stride p*2^e
def mid (p : CTS.Program) (e : Nat) := 3*unit p e
def cycle (p : CTS.Program) (t : Nat) := (t/(2*stride p)).log2
def target (p : CTS.Program) (e : Nat) := proposal p (rank e)
def width (p : CTS.Program) (e : Nat) := match target p e with
  | none => 0
  | some a => dist p a+1

def level (p : CTS.Program) (e t : Nat) :=
  width p e-((mid p e-t)+(t-(mid p e+1)))
def heightAt (p : CTS.Program) (t : Nat) := level p (cycle p t) t
def whereAt (p : CTS.Program) (t : Nat) : Int := stop p+1+t-↑(heightAt p t)

theorem small (u : Nat) : rank u≤u := by
  by_cases n : u=0
  · subst u;simp [rank,Wide.drop];rw [show 1=2^(0:Nat) by decide,Nat.log2_two_pow]
  have a := Nat.le_of_dvd (Nat.pos_of_ne_zero n) (divides u)
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) a

theorem space (p : CTS.Program) (e : Nat) : width p e+3≤unit p e := by
  have u := Four.enough p
  have l := Nat.mul_le_mul_right (2^e) u
  have a : e<2^e := Nat.lt_two_pow_self
  unfold unit width
  split
  · omega
  rename_i x h
  have b := Nat.le_trans (bounded h) (small e)
  change dist p x+1+3≤stride p*2^e
  omega

variable {p : CTS.Program} {e t : Nat}

theorem inside (a : 2*unit p e≤t) (b : t<4*unit p e) : cycle p t=e := by
  have s := Four.enough p
  have l : 2^e≤t/(2*stride p) := by
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm, Nat.mul_assoc]
    exact a
  have r : t/(2*stride p)<2^(e+1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc,
      ←Nat.mul_assoc (stride p), Nat.mul_comm (_*2^e) 2,←Nat.mul_assoc]
    exact b
  have n := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) l)
  have y := (Nat.log2_lt n).mpr r
  have z := (Nat.le_log2 n).mpr l
  unfold cycle
  omega

theorem center (p : CTS.Program) (e : Nat) : cycle p (mid p e)=e := by
  have := space p e
  apply inside <;> unfold mid <;> omega

theorem adjacent (h : 0<heightAt p t ∨ 0<heightAt p (t+1)) : cycle p (t+1)=cycle p t := by
  unfold heightAt level mid at h
  rcases h with h|h
  · have := space p (cycle p t)
    apply inside <;> omega
  have := space p (cycle p (t+1))
  symm
  apply inside <;> omega

theorem motion (p : CTS.Program) (t : Nat) :
    whereAt p t≤whereAt p (t+1) ∧ whereAt p (t+1)≤whereAt p t+2 := by
  unfold whereAt
  by_cases a : 0<heightAt p t ∨ 0<heightAt p (t+1)
  · unfold heightAt level
    rw [adjacent a]
    omega
  omega

theorem pause (g : 0<heightAt p t) :
    whereAt p (t+1)=whereAt p t+1 ↔ t=mid p (cycle p t) := by
  unfold whereAt
  have a := adjacent (Or.inl g)
  unfold heightAt level at *
  rw [a]
  omega

end Rule30.TrackPairRead.Control.Walk
