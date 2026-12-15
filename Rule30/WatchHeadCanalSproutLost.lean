import Rule30.WatchHeadCanalSproutRun

/-! An edit on any earlier data rank excludes a marked parse
at the intact first opportunity. The discrepancy is inherited
through all intervening ordinary Rule 30 steps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Fast (Clock)
open Compass.Pulse (Word)

theorem Fork.noEarlierMark {c : Clock} {n j r size mark : Nat} {w : Word} {x : Row}
    (e : c.E+n=Queue.launch j w) (u : r<j) (a : r<3*mark)
    (h : Rightmost x (c.row n) (c.tap r)) : ¬c.Mark size mark x := by
  rintro ⟨k,v,f,p⟩
  have low : r<k := by
    have := Nat.mod_le (k/3) size
    omega
  let tape := true::v
  let m := c.offset (Queue.launch k tape) (Fast.precision k tape)
  have z : ∀ i>c.tap (Fast.precision k tape), i≤c.d → x i=c.row m i := (c.band ..).mp p
  have large : r+1≤Fast.precision k tape := by simp [tape,Fast.precision];omega
  have eq : (c.E+n)%2^(r+1)=Queue.launch k tape%2^(r+1) := by
    rw [e, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 u) (Queue.aligned ..)),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 low) (Queue.aligned ..))]
  have ref : (c.E+m)%2^(r+1)=Queue.launch k tape%2^(r+1) := by
    unfold m
    rw [c.offset_age]
    obtain ⟨b,g⟩ := Nat.pow_dvd_pow 2 large
    rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have g := (c.test ..).mpr eq
  have o := (c.test ..).mpr ref
  have d : c.tap r≤c.d := by unfold Clock.tap;omega
  have t := ((c.band ..).mp g _ (c.decrease r) d).trans
    ((c.band ..).mp o _ (c.decrease r) d).symm
  exact h.1 ((z _ (c.decreasing large) d).trans t.symm)

namespace Sprout

variable (n : Nat) (a : Bool)

theorem lost {r t : Nat} (l : t≤trigger a) (b : r<9 ∨ r=10) :
    let x := sender n a true false
    ¬x.Mark 4 3 (Fork.viewed x r t (trigger a-t)) := by
  intro x
  have h : t+(trigger a-t)=x.P*hit a := by rw [Nat.add_sub_of_le l];rfl
  have ed := Fork.contrast (r:=r) h
  have e := (arrival a n).1
  rcases b with k|k
  · exact Fork.noEarlierMark e k k ed
  subst r
  exact Fork.noMark e ed _ _

end Sprout
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
