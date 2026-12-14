import Rule30.QuickLamp

/-!
The first high candidate, if one exists, reports at tick 19.
Every other detector is silent forever, including during setup.
The assertion also applies to infinite streams of flags.
-/
namespace Rule30.Quick.Priority

variable {f : Nat → Bool} {k : Nat}

theorem absent (hf : ∀ j, f j=false) (j : Nat) : ¬(lamp j).eventually (wire f) := by
  rintro ⟨t,p⟩
  let k := t+j+1
  let g (i : Nat) := decide (i=k)
  have h : First g k := ⟨by simp [g], by intro i hi;exact decide_eq_false (by omega)⟩
  have e : ∀ i≤(↑(site j)+1+↑t:Int), wire g (0+i)=wire f i := by
    intro i hi
    rw [Int.zero_add]
    apply changed g f k
    · intro a ha
      rw [hf]
      exact decide_eq_false ha
    unfold site base at *
    unfold k
    omega
  have eq (i : Int) (hi : i≤↑(site j)+1) : run (wire g) t i=run (wire f) t i := by
    simpa only [Int.zero_add] using window e t i (by omega)
  apply h.wrong (show j≠k by unfold k;omega) t
  rw [lamp_iff] at p ⊢
  exact ⟨fun i hi => (eq _ (by omega)).trans (p.1 i hi),(eq _ (by omega)).trans p.2⟩

theorem selects (f : Nat → Bool) (j : Nat) :
    (lamp j).eventually (wire f) ↔ First f j := by
  constructor
  · rintro ⟨t,p⟩
    rcases alternatives f with u|⟨k,h⟩
    · exact False.elim (absent u j ⟨t,p⟩)
    by_cases a : j=k
    · exact a.symm ▸ h
    exact False.elim (h.wrong a t p)
  exact fun h => ⟨19,h.on⟩

theorem priority (l : List Bool) (k : Nat) :
    (lamp k).eventually (code.row l) ↔
      l[k]?.getD false=true ∧ ∀ j<k, l[j]?.getD false=false := by
  rw [encoded,selects]
  rfl

theorem starts (f : Nat → Bool) (k : Nat) :
    (lamp k).fires (run (wire f) 19) ↔ First f k :=
  ⟨fun h => (selects f _).mp ⟨19,h⟩, fun h => h.on⟩

theorem quiet (f : Nat → Bool) (k t : Nat) (ht : t<19) :
    ¬(lamp k).fires (run (wire f) t) := by
  intro p
  have a := (selects f k).mp ⟨_,p⟩
  have := a.before t (by omega) p
  omega

theorem First.late (h : First f k) (t : Nat) :
    (lamp k).fires (run (wire f) (21+t)) ↔
      t%8=6 ∧ run (wire f) (21+t) (↑(site k)+1)=true := by
  rw [lamp_iff]
  constructor
  · rintro ⟨a,b⟩
    have e (j : Nat) (hj : j<site k) :
        wall (t%8) j=wall 6 j := by
      have q := a (site k-1-j) (by omega)
      rw [show (1:Int)+↑(site k-1-j:Nat)=↑(site k)+(-↑j) by omega,
        h.left t _ (by omega),show (-(-(↑j:Int))).toNat=j by omega,
        show site k-1-(site k-1-j)=j by omega] at q
      exact q
    have u : ∀ d : Fin 8, wall d.val 0=wall 6 0 → wall d.val 1=wall 6 1 → d.val=6 :=
      by decide
    exact ⟨u ⟨_,Nat.mod_lt _ (by decide)⟩ (e 0 (by unfold site;omega))
      (e 1 (by unfold site;omega)),b⟩
  rintro ⟨u,b⟩
  refine ⟨?_,b⟩
  intro i hi
  rw [show (1:Int)+↑i=↑(site k)+(1+↑i-↑(site k)) by omega,h.left t _ (by omega),
    u,show (-(1+↑i-↑(site k)):Int).toNat=site k-1-i by omega]

theorem First.compare (h : First f k) {z t : Nat} (r : Ready z)
    (e : run (wire f) (21+t) (↑(site k)+1)=run (row z) t 1) :
    (lamp k).fires (run (wire f) (21+t)) ↔ sum.fires (run (row z) t) := by
  rw [h.late t,e,sum_iff,←and_assoc]
  have a := r.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega] at a
  rw [a,Quick.left _ _ (i:=-1) (by decide),center]
  have u : ∀ d : Fin 8, wall d.val 1=true ∧ clock d.val=true ↔ d.val=6 := by decide
  exact and_congr (u ⟨t%8,by omega⟩).symm Iff.rfl

theorem phase (f : Nat → Bool) (k t : Nat) (p : (lamp k).fires (run (wire f) t)) :
    First f k ∧ 19≤t ∧ t%8=3 := by
  have h := (selects f k).mp ⟨_,p⟩
  refine ⟨h,?_⟩
  by_cases lo : t<21
  · have := h.before t lo p
    omega
  obtain ⟨d,rfl⟩ : ∃ d : Nat,t=21+d := ⟨t-21,by omega⟩
  have := ((h.late d).mp p).1
  omega

end Rule30.Quick.Priority
