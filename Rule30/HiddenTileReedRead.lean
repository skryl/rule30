import Rule30.HiddenTileReedInstall

/-! The same site stores the first bit, clears and then stores
the second bit. Both trains of reports are read by one pattern. -/
namespace Rule30.HiddenTile.Reed
open Mast (detector)

def Train (a b : Bool) (n t : Nat) :=
  (a=true ∧ ∃ k,k≤274 ∧ t=275+14*k) ∨
  (b=true ∧ ∃ k,t=4234+n+14*k)

theorem early_iff {a : Bool} {t : Nat} :
    early a t=true ↔ a=true ∧ ∃ k,k≤274 ∧ t=275+14*k := by
  simp only [early,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨g,h⟩,u⟩,v⟩
    exact ⟨g,(t-275)/14,by omega,by omega⟩
  rintro ⟨g,k,h,r⟩
  exact ⟨⟨⟨g,by omega⟩,by omega⟩,by omega⟩

theorem Transcript.reports {x : Row} {a b : Bool} {d n : Nat}
    (h : Transcript a b x d n) (l : d≤4225) (t : Nat) :
    detector.fires (run x t) ↔ Train a b n (d+t) := by
  by_cases g : t<4225-d
  · rw [(h.1 t g).1,early_iff,Train]
    exact (or_iff_left (by rintro ⟨_,k,e⟩;omega)).symm
  have e := h.2.reports (t-(4225-d))
  rw [←run_add,show 4225-d+(t-(4225-d))=t by omega] at e
  rw [e,Train,or_iff_right (by rintro ⟨_,k,u,v⟩;omega)]
  clear e h
  constructor
  · rintro ⟨p,k,u⟩
    exact ⟨p,k,by omega⟩
  rintro ⟨p,k,u⟩
  exact ⟨p,k,by omega⟩

variable (a b : Bool)

theorem reports (t : Nat) :
    detector.fires (run (start a b) t) ↔ Train a b (delay a b) t := by
  simpa only [Nat.zero_add] using (stored a b).reports (by decide) t

theorem breakBetween (t : Nat) (u : 4111<t) (v : t<4346) :
    ¬detector.fires (run (start a b) t) := by
  rw [reports,Train]
  rintro (⟨_,k,h,g⟩|⟨rfl,k,g⟩)
  · omega
  have h : 112≤delay a true := by cases a <;> decide
  omega

theorem firstRead (k : Nat) (l : k≤243) :
    run (start a b) (700+14*k) 0=a ∧
    (detector.fires (run (start a b) (709+14*k)) ↔ a=true) := by
  have h := (stored a b).1 (700+14*k) (by omega)
  refine ⟨h.2 ?_,?_⟩
  · simp only [sample,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  rw [reports,Train]
  constructor
  · rintro (⟨g,_⟩|⟨_,j,v⟩)
    · exact g
    omega
  intro g
  exact .inl ⟨g,k+31,by omega,by omega⟩

theorem lastRead (k : Nat) :
    run (start a b) (4701+14*k) 0=b ∧
    (detector.fires (run (start a b) (4710+14*k)) ↔ b=true) := by
  have u : delay a b≤476 ∧ delay a b%14=0 := by cases a <;> cases b <;> decide
  obtain ⟨j,s⟩ : ∃ j,delay a b+14*j=476+14*k := ⟨(476-delay a b)/14+k,by omega⟩
  have h := (stored a b).2.2.readback j
  rw [←run_add,←run_add,show 4225-0+(delay a b+14*j)=4701+14*k by omega] at h
  refine ⟨h,?_⟩
  rw [reports,Train]
  constructor
  · rintro (⟨_,i,e,f⟩|⟨g,_⟩)
    · omega
    exact g
  intro g
  exact .inr ⟨g,j,by omega⟩

theorem eventually : detector.eventually (start a b) ↔ (a || b)=true := by
  constructor
  · rintro ⟨t,g⟩
    rcases (reports a b t).mp g with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  intro h
  rcases Bool.or_eq_true_iff.mp h with g|g
  · exact ⟨709,((firstRead a b 0 (by decide)).2).mpr g⟩
  exact ⟨4710,((lastRead a b 0).2).mpr g⟩

end Rule30.HiddenTile.Reed
