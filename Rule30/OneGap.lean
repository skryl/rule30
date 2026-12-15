import Rule30.OneOctal
import Rule30.CompassCaliperPanel
import Rule30.CompassQueueFilterLimit

/-! The first lower one supplies a guard for a timer that is late
by a bounded multiple of the current symbol count. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Caliper (width edge ray high leftmost)
open ForwardTandem (opening)
open Pulse (Word)
open CTS (Program)

def gap (p : Program) (t : Nat) := (-2-ray p t).toNat
abbrev period (p : Program) := (panel p).P

variable (p : Program)

theorem between (t : Nat) (h : 0<t) : 0<gap p t ∧ gap p t≤width p t := by
  obtain ⟨u,b,_⟩ := high p h
  have c : edge p t≤ray p t := by
    apply Int.le_of_not_gt
    intro a
    rw [(leftmost p t).2 _ a] at b
    contradiction
  unfold gap
  rw [edge] at c
  omega

theorem same_gap (j m : Nat) :
    gap p (2^j*(2*m+1))=(-2-(panel p).tap j).toNat := by
  have h := high p (Nat.mul_pos (Nat.two_pow_pos j) (by omega : 0<2*m+1))
  rw [gap,h.unique (ForwardTandem.top p j m)]

theorem late (n : Nat) (w : Word) : 3*n<gap p (opening n w) := by
  obtain ⟨k,m,e⟩ := Ruler.decompose (body w+2) (by omega)
  rw [value,e,←Nat.mul_assoc,show 8=2^3 from rfl,←Nat.pow_mul,←Nat.pow_add,same_gap]
  have := Queue.Filter.tap_bound p (3*n+k)
  omega

theorem early (n t : Nat) (w : Word) (a : 0<t) (b : t<opening n w) :
    gap p t ≤ 16*(period p*(opening n w-t)) := by
  obtain ⟨j,m,e⟩ := Ruler.decompose t a
  have f := dyadic n j t w a b (by rw [e];exact Nat.dvd_mul_right ..)
  have v := (between p _ (Nat.two_pow_pos j)).2
  have g : gap p t=gap p (2^j) := by
    rw [e,same_gap]
    simpa using (same_gap p j 0).symm
  have l := Nat.mul_le_mul_left (period p) (Nat.le_of_lt f)
  rw [Nat.mul_left_comm _ 8] at l
  rw [g]
  change gap p (2^j)≤2*(period p*2^j) at v
  omega

theorem guard (n t d : Nat) (w : Word) (a : 0<t) (b : t≤opening n w) (l : d≤3*n) :
    16*(period p*(opening n w-t))+d<gap p t ↔ t=opening n w := by
  constructor
  · intro h
    by_cases e : t<opening n w
    · have := early p n t w a e
      omega
    omega
  rintro rfl
  simpa using Nat.lt_of_le_of_lt l (late p n w)

end Rule30.One
