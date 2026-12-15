import Rule30.ForwardLoomFunnelPort
import Rule30.ForwardLoomCapsuleParse

/-! The incoming pin is the second data tap, with the complete
marker verified there. Losing that pin rules out every complete
parse beginning with the packet, even at another address. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock precision)

section
variable {c : Clock} {n j k : Nat} {w : Word} {y : Row}
    (h : c.E+n=launch j packet)
    (e : ∀i>c.tap (j+4),y i=c.row n i)
    (p : c.parse y k (packet++w)=true)
include h e p

theorem residue {r : Nat} (a : r≤j+4) (b : r≤precision k (packet++w)) :
    launch j packet%2^r=launch k (packet++w)%2^r := by
  have z := Capsule.trim p b
  have q : c.check (c.row n) (launch k (packet++w)) r=true := by
    rw [Clock.check,c.band] at z ⊢
    intro i l u
    have g := Flare.Late.contained c a
    rw [←e i (by omega)]
    exact z i l u
  rw [c.test,h] at q
  exact q

theorem sameAddress : j=k := by
  rcases Nat.lt_trichotomy j k with a|a|a
  · have r := residue h e p (r:=j+1) (by omega) (by unfold precision;omega)
    have d : 2^(j+1)∣launch k (packet++w) :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 a) (aligned ..)
    rw [Fast.digit,Nat.mod_eq_zero_of_dvd d] at r
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos j) r)
  · exact a
  have r := residue h e p (r:=k+1) (by omega) (by unfold precision;omega)
  have d : 2^(k+1)∣launch j packet :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 a) (aligned ..)
  rw [Fast.digit,Nat.mod_eq_zero_of_dvd d] at r
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) r.symm)

theorem necessary : y (c.tap (j+4))=c.row n (c.tap (j+4)) := by
  have a := sameAddress h e p
  subst k
  have q : c.check (c.row n) (launch j (packet++w)) (j+5)=true := by
    rw [c.test,h,added]
    obtain ⟨u,f⟩ := Nat.pow_dvd_pow 2 (show j+5≤limit j packet by unfold limit packet;simp)
    rw [f,Nat.mul_assoc,Nat.add_comm (2^(j+5)*_),Nat.add_mul_mod_self_left]
  have z := Capsule.trim p (show j+5≤precision j (packet++w) by unfold precision packet;simp;omega)
  rw [Clock.check,c.band] at z q
  have b := c.decrease (j+4)
  have f : c.tap (j+4)≤c.d := by unfold Clock.tap;omega
  exact (z _ b f).trans (q _ b f).symm

end
end Rule30.ForwardLoom.Funnel
