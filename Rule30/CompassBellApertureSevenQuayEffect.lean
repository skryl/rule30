import Rule30.CompassBellApertureSevenQuayStation

/-!
Redirect a single generated instruction after activation. On the
physical side flip the one corresponding cell, then resume both
runs without any further changes.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quay
open Well (scanner Fires choose play)
open Harbor (detector out due block observed)
open Spring (Controls atRound)

variable {m r : Nat}

theorem earlier (s : Row) {n : Nat} (h : n≤r) :
    block s (atRound r) n=run s (15*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,ih (by omega),Spring.replace,if_neg (by simp [atRound,show n≠r by omega]),
      ←run_add,←run_add,show 15*n+13+2=15*(n+1) by omega]

theorem later (s : Row) (r k : Nat) :
    observed s (atRound r) (r+1+k)=run (flip (run s (due r)) 3) (15*(k+1)) 3 := by
  have u : block s (atRound r) (r+1+k)=run (flip (run s (due r)) 3) (2+15*k) := by
    induction k with
    | zero =>
      rw [Nat.add_zero,block,earlier _ (Nat.le_refl r),Spring.replace,
        if_pos (by simp [atRound]),←run_add]
      rfl
    | succ k ih =>
      rw [←Nat.add_assoc,block,ih,Spring.replace,
        if_neg (by simp [atRound,show r+1+k≠r by omega]),
        ←run_add,←run_add,show 2+15*k+13+2=2+15*(k+1) by omega]
  rw [observed,Harbor.probe,u,←run_add,show 2+15*k+13=15*(k+1) by omega]

theorem effect (b : Bool) (h : m<r) (k : Nat) :
    let s := row m b
    run (flip (run s (due r)) 3) (15*(k+1)) 3= !(out s (r+1+k)) := by
  obtain ⟨l,rfl⟩ : ∃ l,r=m+1+l := ⟨r-(m+1),by omega⟩
  have u := (awake m b).1.effect l k
  rw [out,←run_add,←run_add,show 15*(m+1)+due l=due (m+1+l) by unfold due;omega,
    show 15*(m+1)+due (l+1+k)=due (m+1+l+1+k) by unfold due;omega] at u
  exact u

theorem opposite (b : Bool) (h : m<r) :
    let σ := machine
    let s := row m b
    let y := iterateSource CTS.next (source m b)
    let z := flip (run s (due r)) 3
    ∃ i, (source m b).tape.length≤i ∧ Fires σ (out s r) (y i) ∧
      ∃ t : Nat → Nat, (∀ n k,n<k → t n<t k) ∧
        let q := iterateSource CTS.next (choose σ (out s r) true (y i))
        (∀ k,
          let v := run z (15*(k+1)) 3
          v= !(out s (r+1+k)) ∧ Fires σ v (q (t k))) ∧
        (∀ j,(scanner σ).Mark (q j) ↔ ∃ k,t k=j ∧ out s (r+1+k)=false) ∧
        (∀ u,0<u → (detector.fires (run z u) ↔
          ∃ k,u=15*(k+1) ∧ (scanner σ).Mark (q (t k)))) := by
  let σ := machine
  let s := row m b
  let a : Well.Config σ := initial σ (controller m b) (seed m)
  let y := iterateSource CTS.next a
  let x := observed s (atRound r)
  let z := flip (run s (due r)) 3
  have u : Untouched m (atRound r) := fun n v => by simp [atRound,show n≠r by omega]
  obtain ⟨j,g,_,_,f,w⟩ := (flight u b).schedule (placed m b) σ
  let d := play σ (Well.signal j (atRound r)) a
  have p : d (j r)=y (j r) := Well.before g a (Nat.le_refl _)
  have v : x r=out s r := by
    unfold x observed Harbor.probe
    rw [earlier _ (Nat.le_refl r),←run_add];rfl
  have e : Fires σ (out s r) (y (j r)) := by rw [←p,←v];exact f r
  let q := choose σ (out s r) true (y (j r))
  have l : d (j r+1)=q := by
    have u : d (j r+1)=choose σ (decide ((d (j r)).phase=Well.port σ true))
        (Well.signal j (atRound r) (j r)) (d (j r)) := rfl
    rw [u,p,e.choice,(Well.onetime g _).mpr rfl]
  let t k := j (r+1+k)-(j r+1)
  have adjust (k : Nat) : j r+1+t k=j (r+1+k) :=
    Nat.add_sub_of_le (g _ _ (by omega))
  have value (k : Nat) : Fires σ (run z (15*(k+1)) 3) (iterateSource CTS.next q (t k)) := by
    rw [←Well.after g a q l,adjust,←later]
    exact f _
  refine ⟨j r,generated (f r),e,t,?_,fun k => ⟨effect b h k,value k⟩,?_,?_⟩
  · intro n k v
    have := g (r+1+n) (r+1+k) (by omega)
    rw [←adjust,←adjust] at this;omega
  · intro i
    change (scanner σ).Mark (iterateSource CTS.next q i) ↔ _
    rw [←Well.after g a q l,w]
    constructor
    · rintro ⟨n,d,z⟩
      have o : r<n := by
        rcases Nat.lt_trichotomy r n with l|l|l
        · exact l
        · subst n;omega
        have := g _ _ l;omega
      obtain ⟨k,rfl⟩ : ∃ k,n=r+1+k := ⟨n-(r+1),by omega⟩
      rw [later,effect b h,Bool.not_eq_true'] at z
      exact ⟨k,by unfold t;omega,z⟩
    rintro ⟨k,rfl,d⟩
    exact ⟨_,(adjust k).symm,by rw [later,effect b h,d];rfl⟩
  intro i hi
  obtain ⟨c,l0⟩ := u.active b h
  rw [earlier _ (Nat.le_refl r)] at l0
  obtain ⟨k,j0⟩ := l0.edited 0
  rw [←run_add,show 15*r+due 0=due r by unfold due;omega] at k j0
  by_cases eq : i=1
  · subst i
    exact iff_of_false k (by rintro ⟨n,v,_⟩;omega)
  have t0 := j0.every (i-2)
  rw [←run_add,show 2+(i-2)=i by omega] at t0
  rw [t0]
  apply exists_congr
  intro n
  rw [out,due,←run_add,show 2+(15*n+13)=15*(n+1) by omega]
  exact and_congr (by omega) (value n).mark.symm

end Rule30.Watched.Control.Seven.Edge.Quay
