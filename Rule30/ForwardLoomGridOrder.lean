import Rule30.ForwardLoomGridVeto

/-! Off-diagonal contact is never a legal launch. If a Queue
strobe does coincide with the aperture, every candidate parse there
has address one modulo three. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision digit)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed live)
open Spark.Source (program)

def Order (k a : Nat) := ∃u,a=2^k*u ∧ u%2=1

namespace Order
variable {k a b i j : Nat}

theorem low (h : Order k a) : a%2^(k+1)=2^k := by
  obtain ⟨u,rfl,g⟩ := h
  rw [Nat.pow_succ,Nat.mul_mod_mul_left,g,Nat.mul_one]

theorem ofLow (h : a%2^(k+1)=2^k) : Order k a := by
  have e := Nat.mod_add_div a (2^(k+1))
  rw [h,Nat.pow_succ,Nat.mul_assoc] at e
  exact ⟨2*(a/(2^k*2))+1,by rw [Nat.mul_succ];omega,by omega⟩

theorem mul (h : Order k a) (g : b%2=1) : Order k (b*a) := by
  obtain ⟨u,rfl,e⟩ := h
  exact ⟨b*u,Nat.mul_left_comm ..,by rw [Nat.mul_mod,g,e]⟩

theorem unique (h : Order i a) (g : Order j a) : i=j := by
  have le {x y : Nat} (p : Order x a) (q : Order y a) : x≤y := by
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨u,rfl,_⟩ := p
    have d : 2^(y+1)∣2^x*u := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 l) _
    have e := q.low
    rw [Nat.mod_eq_zero_of_dvd d] at e
    exact Nat.ne_of_gt (Nat.two_pow_pos y) e.symm
  exact Nat.le_antisymm (le h g) (le g h)

theorem lower (h : Order i a) (l : i<k) (u : a%2^k=b%2^k) : Order i b := by
  have d := Nat.pow_dvd_pow 2 l
  apply ofLow
  rw [←Nat.mod_mod_of_dvd b d,←u,Nat.mod_mod_of_dvd _ d,h.low]

theorem parsed {c : Clock} {d : Nat} {w : Word} (a : c.parse (c.row d) k w=true) :
    Order k (c.E+d) := by
  rw [Clock.parse,c.test] at a
  exact (ofLow (digit k w)).lower (by unfold precision;omega : k<precision k w) a.symm

end Order

variable (n : Nat) {i j k d : Nat} {w : Word}

theorem strobe (i : Nat) (l : j≤n) (e : (clock n i j).P*d=ticks n i) :
    adjust n j*((clock n i j).E+d)=date n i j := by
  rw [period,multiplier n l,←Nat.mul_assoc, Nat.mul_assoc (16*baseRate n),ticks] at e
  have z : 0<16*baseRate n := Nat.mul_pos (by decide) (by unfold baseRate Lens.factor;omega)
  rw [Nat.mul_add,Nat.eq_of_mul_eq_mul_left z e];rfl

theorem address (h : i≤n) (l : j≤n) (a : j≠i) (e : (clock n i j).P*d=ticks n i)
    (g : (clock n i j).parse ((clock n i j).row d) k w=true) : k=order n i j := by
  have b := (Order.parsed g).mul (oddAdjust n l)
  rw [strobe n i l e] at b
  exact b.unique (physical n h l a)

theorem unrelated (h : i≤n) (l : j≤n) (a : j≠i) (e : (clock n i j).P*d=ticks n i)
    (r : Nat) (v : Word) : (clock n i j).parse ((clock n i j).row d) (3*r) v=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have b := address n h l a e p
  have := off n i j;omega

theorem wrong (h : i≤n) (l : j≤n) (a : j≠i) (k : Nat) :
    stamp n i j k≠ticks n i := by
  intro e
  have p : live program (input n i j) k := fun r _ => permanent n h l a r
  exact Bool.false_ne_true ((unrelated n h l a e k _).symm.trans (launched n p))

end Rule30.ForwardLoom.Grid
