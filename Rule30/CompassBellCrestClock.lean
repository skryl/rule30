import Rule30.CompassBellCrestPulse

/-!
Index physical arrival times in chronological order. Time gaps
when the chosen pair moves are silent. Each alarm ends with a one
at the right-hand site of a pair that stayed fixed for that test.
The proof uses the equivalent comparison at departure.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Reader

variable (r : Reader)

def cursor : Nat → Nat
  | 0 => 0
  | u+1 =>
    let t := cursor u
    if time r.post t=u then t+1 else t

def sounds (u : Nat) : Bool :=
  let t := r.cursor u
  decide (time r.post t=u) && r.flag t

theorem earlier {i j : Nat} (l : i<j) : time r.post i<time r.post j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := (r.walk j).1
    by_cases e : i=j
    · rwa [e]
    exact Nat.lt_trans (ih (by omega)) a

theorem pending (u : Nat) :
    u≤time r.post (r.cursor u) ∧ ∀ i<r.cursor u, time r.post i<u := by
  induction u with
  | zero => exact ⟨Nat.zero_le _,by rw [cursor];omega⟩
  | succ u ih =>
    rw [cursor]
    split
    · rename_i e
      refine ⟨by have := (r.walk (r.cursor u)).1;omega,?_⟩
      intro i l
      by_cases h : i=r.cursor u
      · rw [h];omega
      exact Nat.lt_succ_of_lt (ih.2 i (by omega))
    exact ⟨by omega,fun i l => Nat.lt_succ_of_lt (ih.2 i l)⟩

theorem present (t : Nat) : r.cursor (time r.post t)=t := by
  have h := r.pending (time r.post t)
  rcases Nat.lt_trichotomy (r.cursor (time r.post t)) t with a|a|a
  · exact False.elim (Nat.not_le_of_gt (r.earlier a) h.1)
  · exact a
  exact False.elim ((Nat.lt_irrefl _) (h.2 t a))

theorem atTime (t : Nat) : r.sounds (time r.post t)=r.flag t := by
  simp only [sounds,r.present,decide_true,Bool.true_and]

theorem physical (u : Nat) :
    r.sounds u=true ↔ ∃ t, time r.post t=u ∧ r.pair t := by
  constructor
  · simp only [sounds,Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => ⟨_,h.1,(r.observed _).mp h.2⟩
  rintro ⟨t,rfl,h⟩
  rw [r.atTime,r.observed]
  exact h

theorem written (u : Nat) (h : r.sounds u=true) :
    run r.x u (site r.data r.post (r.cursor u))=true := by
  obtain ⟨t,rfl,g⟩ := (r.physical u).mp h
  rw [r.present]
  exact g.2.2.2

theorem first {t : Nat} (h : r.flag t=true ∧ ∀ i<t, r.flag i=false) :
    r.sounds (time r.post t)=true ∧ ∀ u<time r.post t, r.sounds u=false := by
  refine ⟨(r.atTime t).trans h.1,?_⟩
  intro u l
  rw [←Bool.not_eq_true,r.physical]
  rintro ⟨i,rfl,v⟩
  have e := (r.observed i).mpr v
  rcases Nat.lt_trichotomy i t with a|rfl|a
  · rw [h.2 i a] at e;contradiction
  · omega
  have := r.earlier a
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Reader
