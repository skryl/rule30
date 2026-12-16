import Rule30.PentaPulseRead

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

/-- The probe pauses on entering 2^(d²), once for each positive d.
This is a single path with no input or table parameter. -/
def begin (d : Nat) := 2^(d*d)
def lag : Nat → Nat
  | 0 => 0
  | t+1 => if t+1=begin (lag t+1) then lag t+1 else lag t
def site (t : Nat) : Int := ↑t-↑(lag t)
def trace (x : Row) (t : Nat) := run x t (site t)

theorem double (d : Nat) : 2*begin d≤begin (d+1) := by
  unfold begin
  rw [Nat.mul_comm 2,Nat.mul_succ (d+1),Nat.succ_mul,←Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem grows (h : d<k) : begin d<begin k :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le
    (show begin d<2*begin d by have : 0<begin d := Nat.two_pow_pos _;omega) (double d))
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul h h))

theorem unit (t : Nat) : site (t+1)=site t ∨ site (t+1)=site t+1 := by
  simp only [site,lag]
  split <;> omega

theorem interval (t : Nat) : (t=0 ∨ begin (lag t)≤t) ∧ t<begin (lag t+1) := by
  induction t with
  | zero => exact ⟨.inl rfl,by decide⟩
  | succ t ih =>
    rw [lag]
    split
    · rename_i h
      have a : begin (lag t+1)<begin (lag t+1+1) := grows (Nat.lt_succ_self _)
      omega
    have b : t=0 → begin (lag t)=1 := by intro f;rw [f];rfl
    omega

theorem focus (l : begin d≤t) (u : t<begin (d+1)) : lag t=d := by
  obtain ⟨a,b⟩ := interval t
  have z : 0<begin d := Nat.two_pow_pos _
  rcases Nat.lt_trichotomy (lag t) d with h|h|h
  · have q := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.mul_le_mul h h)
    change begin (lag t+1)≤begin d at q
    omega
  · exact h
  have q := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.mul_le_mul h h)
  change begin (d+1)≤begin (lag t) at q
  omega

end Rule30.Penta.Path
