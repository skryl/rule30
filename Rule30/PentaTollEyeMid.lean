import Rule30.PentaTollEyeLag

/-! Each encoded pair of counters has exactly one central
X marker. Long intervals spelling such a pair cannot lie in
the periodic part of a trace. -/
namespace Rule30.Penta.Toll.Eye
set_option Elab.async false
variable {Q : Type}

def marker : Triad.Token Q → Bool
  | .base (.current _ false .mid) => true
  | _ => false

theorem wingFree (pc : Q) (r b : Bool) (n : Nat) :
    ((Counter.wing (.current pc r) b n).map Triad.Token.base).filter marker=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro a e
  obtain ⟨c,f,rfl⟩ := List.mem_map.mp e
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp f
  cases r <;> simp [marker]

theorem unique (s : Two.Config Q) :
    ((Triad.beginAt s).filter marker).length=1 := by
  simp only [Triad.beginAt,Triad.encoded,Counter.input,Counter.block,
    List.map_append,List.filter_append,wingFree]
  rfl

def tally (a : Nat → Triad.Token Q) (w : Nat → Bool) (j n : Nat) :=
  ((record a w j n).filter marker).length

variable {a : Nat → Triad.Token Q} {w : Nat → Bool} {j d : Nat}

theorem tally_add (n m : Nat) : tally a w j (n+m)=tally a w j n+tally a w (j+n) m := by
  rw [tally,merge,List.filter_append,List.length_append];rfl

theorem tally_le {n m : Nat} (h : n≤m) : tally a w j n≤tally a w j m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tally_add]
  omega

theorem noHits {n : Nat} (p : 0<d) (r : ∀m,d+m≤n → tally a w (j+d) m=tally a w j m)
    (e : tally a w j d=0) : tally a w j n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n≤d
    · exact Nat.eq_zero_of_le_zero (Nat.le_trans (tally_le h) (Nat.le_of_eq e))
    rw [←Nat.add_sub_of_le (show d≤n by omega),tally_add,e,Nat.zero_add,r _ (by omega)]
    exact ih _ (by omega) (fun m l => r m (by omega))

theorem noOne {n : Nat} (p : 0<d) (r : ∀m,d+m≤n → tally a w (j+d) m=tally a w j m)
    (l : 2*d≤n) : tally a w j n≠1 := by
  intro h
  have g : tally a w j (d+d)≤tally a w j n := tally_le (by omega)
  rw [tally_add,r _ (by omega)] at g
  rw [noHits p r (by omega)] at h
  contradiction

end Rule30.Penta.Toll.Eye
