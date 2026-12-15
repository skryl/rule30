import Rule30.CompassBellApertureSevenSoundCensusRank

/-! Two off-timetable appointments. Neither admits even a
one-symbol tape parse at any address. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open SparseTag.Strike (Bad)
open ForwardLoom.Dial (Trial)

variable (n : Nat) (r : Bool)

theorem far : low r≤high n ∧ high n≤target n := by
  constructor <;> apply Nat.pow_le_pow_right (by decide : 0<2)
  · unfold level;split <;> omega
  unfold index length;omega

theorem gap : level r+6≤3*(8*(2+n))+13 := by
  unfold level;split <;> omega

theorem small : level r+6≤3*index n := by
  have := gap n r
  unfold index length;omega

theorem bad : Bad (level r) (missDate n r) := by
  have l : 2^(level r+6)∣high n := Nat.pow_dvd_pow 2 (gap n r)
  have u : 2^(level r+6)∣target n := Nat.pow_dvd_pow 2 (small n r)
  have b := far n r
  apply SparseTag.Strike.bad u
  cases r with
  | false =>
    right
    have e : missDate n false+2^(level false)=target n+high n := by
      change missDate n false+low false=_
      rw [missDate,if_neg (by decide),Nat.sub_add_cancel (by omega)]
    rw [SparseTag.Strike.Gap,e,Nat.mod_eq_zero_of_dvd u,Nat.mod_eq_zero_of_dvd (Nat.dvd_add u l)]
  | true =>
    left
    have e : missDate n true+high n=target n+2^(level true) := by
      rw [missDate,if_pos rfl,Nat.sub_add_cancel (by omega)];rfl
    obtain ⟨a,g⟩ := l
    rw [SparseTag.Strike.Gap,←e,g,Nat.add_mul_mod_self_left]

theorem valuation : ∃u,missDate n r=2^(level r)*u ∧ u%2=1 := by
  have a := (bad n r).bit
  obtain ⟨v,h⟩ : 2^(level r)∣missDate n r := by
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ (level r))),a,Nat.mod_self]
  rw [h,Nat.pow_succ,Nat.mul_mod_mul_left] at a
  exact ⟨v,h,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (a.trans (Nat.mul_one _).symm)⟩

def note := Trial.mk (level r) (missDate n r) false
def notes (n : Nat) := [note n false,note n true]

theorem valid : (note n r).valid (site n) := by
  have h := small n r
  exact ⟨by change level r+4≤3*index n+2;omega,valuation n r⟩

theorem clear : ForwardLoom.Dial.clear (notes n) (site n) := by
  constructor
  · intro a h
    simp only [notes,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact valid n _
  simp [notes,ForwardLoom.Dial.earlier,note,level]

end Rule30.Watched.Control.Seven.Edge.Sound.Census
