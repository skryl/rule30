import Rule30.CompassBellApertureSevenSoundPowerReader

/-! At the sample in an ongoing write there is no alternative
Queue parse whatsoever, even of an empty tape at an unaligned
address. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

private theorem sameOrder {x v j : Nat}
    (a : x%2^(v+1)=2^v) (b : x%2^(j+1)=2^j) : j=v := by
  have u (m n : Nat) (h : x%2^(m+1)=2^m) (g : x%2^(n+1)=2^n) : n≤m := by
    apply Nat.le_of_not_lt
    intro l
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : m+1≤n+1)),g,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 l)] at h
    exact Nat.ne_of_gt (Nat.two_pow_pos m) h.symm
  exact Nat.le_antisymm (u _ _ a b) (u _ _ b a)

private theorem noEmpty {x v y : Nat} (a : x%2^(v+1)=2^v)
    (g : SparseTag.Strike.Gap v y x) (d : 2^(v+6)∣y) (j : Nat) :
    x%2^(j+3)≠2^j := by
  intro h
  have b : x%2^(j+1)=2^j := by
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : j+1≤j+3)),h,
      Nat.mod_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega))]
  have e := sameOrder a b
  subst j
  rw [SparseTag.Strike.Gap,Nat.mod_eq_zero_of_dvd d] at g
  have u : 2^(v+3)∣x+2^v := Nat.dvd_trans
    (Nat.pow_dvd_pow 2 (by omega : v+3≤v+6)) (Nat.dvd_of_mod_eq_zero g.symm)
  have r := Nat.mod_eq_zero_of_dvd u
  have p := Nat.two_pow_pos v
  rw [←Nat.mod_add_mod,h,Nat.pow_add,show 2^3=8 from rfl,Nat.mod_eq_of_lt (by omega)] at r
  omega

theorem noParse (w : Bits) (h : ¬Power (number w)) (j : Nat) (v : Bits) :
    let c := clock w
    c.parse (c.row (age w)) j v=false := by
  cases v with
  | cons b x => exact (off w h).excludes j b x
  | nil =>
    apply Bool.eq_false_iff.mpr
    intro u
    rw [Fast.Clock.parse,Fast.Clock.test,vacant,show Fast.precision j []=j+3 from rfl,
      Nat.mod_eq_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega))] at u
    have l : number w<top (bracket w) :=
      Nat.lt_of_le_of_ne (brackets w).2 (fun e => h ((choose w).mpr e))
    have g := (apart w.length _ _ l).add (delay w.length (bracket w))
    change SparseTag.Strike.Gap _ (date w.length (bracket w) (top (bracket w)))
      (date w.length (bracket w) (number w)) at g
    rw [finalDate,←arrival,←(seed w).1] at g
    exact noEmpty (off w h).bit g
      (Nat.pow_dvd_pow 2 (small w.length _ _ (brackets w).2)) j u

end Rule30.Watched.Control.Seven.Edge.Sound.Population
