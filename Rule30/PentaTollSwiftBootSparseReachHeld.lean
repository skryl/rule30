import Rule30.PentaTollSwiftBootReachPair
import Rule30.PentaTollSwiftBootSparseHeld

/-! Restrict each held test to the last enabled group and then
follow a single path back through the candidate orbit. No state of
the simulated CM2 program enters this adaptive cutoff. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Held
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def watched (g : Nat) :=
  Nine.fixed.openAt (3*g) || Nine.fixed.openAt (3*g+1) || Nine.fixed.openAt (3*g+2)

def latest : Nat → Nat
  | 0 => 0
  | n+1 => if watched n then n else latest n

theorem boundedDate (n : Nat) : latest n≤n-1 := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [latest];split <;> omega

theorem includes {g n : Nat} (l : g<n)
    (a : ∃r,r<3 ∧ Nine.fixed.openAt (3*g+r)=true) : g≤latest n := by
  have v : watched g=true := by
    obtain ⟨r,h,t⟩ := a
    rw [watched,Bool.or_eq_true,Bool.or_eq_true]
    have u : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases u with rfl|rfl|rfl
    · exact Or.inl (Or.inl t)
    · exact Or.inl (Or.inr t)
    exact Or.inr t
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : g=n
    · subst n;rw [latest,if_pos v];exact Nat.le_refl _
    rw [latest]
    split
    · omega
    exact ih (by omega)

def cutoff (n : Nat) := 417222*latest n-344

def reach (e : Period) (n : Nat) (u : List Nat) :=
  if latest n=0 then 0 else (Reach.quick (install e u) (cutoff n) 220-7).toNat

theorem limit (e : Period) (n : Nat) (u : List Nat) : reach e n u≤radius n := by
  have d := boundedDate n
  have f := Reach.bounds (install e u) (cutoff n) 220
  have z := (Reach.tight (install e u) (cutoff n) 220).2
  unfold radius reach
  split <;> unfold cutoff at * <;> omega

variable {e : Period} {n : Nat} {u v : List Nat}

theorem common (h : ∀i,i<reach e n u → (i∈u ↔ i∈v)) :
    reach e n u=reach e n v ∧
      (latest n≠0 → ∀t,t≤cutoff n → ∀j : Int,j≤220 → run (install e u) t j=run (install e v) t j) := by
  by_cases r : latest n=0
  · exact ⟨by rw [reach,reach,if_pos r,if_pos r],fun f=>False.elim (f r)⟩
  have f : ∀i,i≤Reach.quick (install e u) (cutoff n) 220 → install e u i=install e v i := by
    intro i a
    exact agree e u v _ h i (by rw [reach,if_neg r];omega)
  have g := Reach.screens (Int.le_refl 220) f
  exact ⟨by rw [reach,reach,g.1],fun _=>g.2.2⟩

theorem retain (h : ∀i,i<reach e n u → (i∈u ↔ i∈v))
    {g : Nat} (l : g<n) (a : ∃r,r<3 ∧ Nine.fixed.openAt (3*g+r)=true) :
    Hold.sample (install e u) g=Hold.sample (install e v) g ∧
    Nine.fixed.laterBit (voice (install e u)) g=Nine.fixed.laterBit (voice (install e v)) g := by
  have j := includes l a
  have r := (common h).2
  constructor
  · rw [Hold.sample,Hold.sample]
    split
    · rfl
    exact r (by omega) _ (by unfold cutoff;omega) 220 (Int.le_refl _)
  rw [Nine.Code.laterBit,Nine.Code.laterBit]
  split
  · rfl
  have z := Nine.fixed.pos
  have w := Nine.fixed.aligned
  rw [voice,voice]
  apply r (by omega) _ _ _ (by decide)
  unfold cutoff length offset
  split
  · omega
  split <;> omega

variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem adapt (h : ∀i,i<reach e n u → (i∈u ↔ i∈v)) : check p σ e u n ↔ check p σ e v n := by
  constructor <;> intro f g l a
  · obtain ⟨s,t⟩ := retain h l a
    rw [←s,←t]
    exact f g l a
  obtain ⟨s,t⟩ := retain h l a
  rw [s,t]
  exact f g l a

def bounded (e : Period) (k n : Nat) :=
  ∃s : List Nat,s.length≤k ∧ (∀i,i∈s → i<reach e n s) ∧ check p σ e s n

theorem smaller (e : Period) (k n : Nat) :
    bounded p σ e k n ↔ Finite (check p σ e) radius k n := by
  constructor
  · rintro ⟨s,l,a,v⟩
    exact ⟨s,l,fun i t=>Nat.lt_of_lt_of_le (a i t) (limit e n s),v⟩
  rintro ⟨s,l,_,v⟩
  let w := s.filter (fun i=>decide (i<reach e n s))
  have h : ∀i,i<reach e n s → (i∈s ↔ i∈w) := by
    intro i r
    simp [w,r]
  refine ⟨w,Nat.le_trans (List.length_filter_le _ _) l,?_,(adapt p σ h).mp v⟩
  intro i a
  rw [←(common h).1]
  exact of_decide_eq_true (List.mem_filter.mp a).2

theorem compact (e : Period) (k : Nat) :
    (∀n,bounded p σ e k n) ↔
      ∃s : List Nat,s.length≤k ∧ Hold.Returns p σ (install e s) := by
  simp only [smaller,criterion]

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Held
