import Rule30.CouplerRankGap

/-! The rightmost changed cell determines the exact residue width
shared by any successful reparse and the original orbit. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)

variable {c : Clock} {n m j k r : Nat} {u v : Word} {x : Row} {d : Int}

private theorem low {a b : Nat} (l : r≤b) :
    (c.E+c.offset a b)%2^r=a%2^r := by
  rw [c.offset_age]
  obtain ⟨w,g⟩ := Nat.pow_dvd_pow 2 l
  rw [g,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem shared (e : c.E+n=age j u) (h : Rightmost x (c.row n) d)
    (p : parse c m x k v=true) (b : d≤c.d) (l : r≤bits c m k v) :
    age j u%2^r=age k v%2^r ↔ d≤c.tap r := by
  let s := c.offset (age k v) (bits c m k v)
  have z : ∀i>c.tap (bits c m k v), i≤c.d → x i=c.row s i := (c.band ..).mp p
  have a : c.tap (bits c m k v)≤c.tap r := by
    rcases Nat.eq_or_lt_of_le l with f|f
    · rw [f];exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing f)
  constructor
  · intro g
    apply Int.le_of_not_gt
    intro f
    have q : c.check (c.row n) (age k v) r=true := (c.test ..).mpr (by rw [e,g])
    have o : c.check (c.row s) (age k v) r=true := (c.test ..).mpr (low l)
    have r₁ := (c.band ..).mp q d f b
    have r₂ := (c.band ..).mp o d f b
    exact h.1 (((z d (by omega) b).trans r₂).trans r₁.symm)
  intro g
  have r₁ : c.matchesAt (c.row n) (c.row s) r=true :=
    (c.band ..).mpr (fun i f y => (h.2 i (by omega)).symm.trans (z i (by omega) y))
  have q := (c.residue ..).mp r₁
  rw [←e,←Nat.add_mod_mod,q,Nat.add_mod_mod]
  exact low l

theorem address (e : c.E+n=age j u) (h : Rightmost x (c.row n) d)
    (p : parse c m x k v=true) (b : d≤c.tap (j+1)) : j=k := by
  have f : d≤c.d := by unfold Clock.tap at b;omega
  rcases Nat.lt_trichotomy j k with l|l|l
  · have g := (shared e h p f (by unfold bits;omega : j+1≤bits c m k v)).mpr b
    have z : 2^(j+1)∣age k v := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Queue.Binary.aligned ..)
    rw [Queue.Binary.digit,Nat.mod_eq_zero_of_dvd z] at g
    exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos j) g)
  · exact l
  have q := c.decreasing (show k+1<j+1 by omega)
  have g := (shared e h p f (by unfold bits;omega : k+1≤bits c m k v)).mpr (by omega)
  have z : 2^(k+1)∣age j u := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Queue.Binary.aligned ..)
  rw [Queue.Binary.digit,Nat.mod_eq_zero_of_dvd z] at g
  exact False.elim (Nat.ne_of_gt (Nat.two_pow_pos k) g.symm)

end Rule30.Coupler.Rank
