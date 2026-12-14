import Rule30.CompassRingBand

/-!
A fixed count of repeated clearances, followed by one comparison
against a band of the earlier row. All time variables count strobes.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open HeadPilot (q live)

theorem aligned {j s : Nat} (h : 2^j ∣ s) :
    q.First (live s) (q.clear j) (2^j) :=
  clearance (Nat.two_pow_pos j) (Nat.le_refl _) (Nat.dvd_add h (Nat.dvd_refl _))

theorem marks {j s : Nat} (h : 2^j ∣ s) (m t : Nat) :
    q.Marks j m (live s) t ↔ t=2^j*m := by
  induction m generalizing s t with
  | zero => simp [Queue.Panel.Marks]
  | succ m ih =>
    have u := aligned h
    have a := ih (Nat.dvd_add h (Nat.dvd_refl (2^j)))
    rw [Queue.Panel.Marks,Nat.mul_succ]
    constructor
    · rintro ⟨v,d,p,rfl,r⟩
      have e := q.firstUnique p u
      subst v
      rw [advance] at r
      rw [(a d).mp r,Nat.add_comm]
    refine fun e => ⟨2^j,2^j*m,u,by omega,?_⟩
    rw [advance]
    exact (a _).mpr rfl

theorem trim (s j m d : Nat) :
    q.matchesAt (live s) (live (2^j*m+d)) j=q.matchesAt (live s) (live d) j := by
  rw [same,same,Bool.eq_iff_iff,q.band,q.band,Nat.add_comm]
  constructor <;> intro h i lo hi
  · rw [←q.periodic d j m i lo];exact h _ lo hi
  rw [q.periodic d j m i lo];exact h _ lo hi

theorem firstReturn {j s d : Nat} (m : Nat) (a : 2^j ∣ s) (b : 0<d) (c : d≤2^j) :
    q.Restore (live (2^j*m+d)) j (live s) d := by
  have r := restore a b c
  refine ⟨b,?_,?_⟩
  · dsimp only
    rw [advance,trim,←advance]
    exact r.2.1
  intro u hu hi
  dsimp only
  rw [advance,trim,←advance]
  exact r.2.2 u hu hi

theorem returnTime {j s d : Nat} (m : Nat) (a : 2^j ∣ s) (b : 0<d) (c : d≤2^j)
    (t : Nat) :
    q.Restore (live (2^j*m+d)) j (live s) t ↔ t=d := by
  have z := firstReturn m a b c
  exact ⟨fun p => q.firstUnique p z,fun e => e.symm ▸ z⟩

end Rule30.Rotor.Front.Pair.Compass.Ring
