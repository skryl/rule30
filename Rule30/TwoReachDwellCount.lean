import Rule30.TwoReachDwellEnable

/-!
Uniformly few enabled slots on a single operand pair. Even as the
horizon increases without bound, there are at most P(M) enabled
clauses for M labels. Program enumeration only occurs in the proof.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (State Table Label)
open Paths (Path history)
variable {m h : Nat} {s : State m} {w : Path m}

/-- Existence only. No program list is used to generate an input. -/
theorem tables (m : Nat) :
    ∃ u : List (Table m), u.length=Pool.choices m^(m+1) ∧ ∀ p, p∈u := by
  suffices ∀ n, ∃ u : List (Fin n → Instr (Label m)), u.length=Pool.choices m^n ∧
      ∀ p, p∈u from this (m+1)
  intro n
  induction n with
  | zero =>
    refine ⟨[fun i => Fin.elim0 i],rfl,?_⟩
    intro p
    rw [List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨u,l,h⟩ := ih
    let f := fun (a : Instr (Label m)) (v : Fin n → Instr (Label m)) =>
      Fin.cases (motive:=fun _ => Instr (Label m)) a v
    refine ⟨Pool.cross (Pool.catalog m) u f,?_,?_⟩
    · rw [Pool.cross_len,Pool.count,l,Nat.pow_succ,Nat.mul_comm]
    intro p
    have e : f (p 0) (fun i => p i.succ)=p := by
      funext i
      exact Fin.cases (by rfl) (fun _ => rfl) i
    exact e ▸ Pool.cross_mem f (Pool.complete (p 0)) (h (fun i => p i.succ))

theorem accepted_by (g : w∈batch s.pc h) (e : enabled s m s.pc w=true) :
    ∃ p : Table m, verdict p s w=true := by
  obtain ⟨_,f⟩ := List.mem_filter.mp g
  rw [eligible,Bool.and_eq_true,Pool.possibleRows_iff] at f
  obtain ⟨a,p,l⟩ := f
  simp only [enabled,Bool.and_eq_true] at e
  exact ⟨p,by rw [verdict,Paths.valid,Paths.check,Pool.split_tests,a,l,e.1.2,e.2];rfl⟩

theorem batch_bound (s : State m) (h : Nat) :
    ((through s.pc h).filter (enabled s m s.pc)).length≤Pool.choices m^(m+1) := by
  obtain ⟨u,l,g⟩ := tables m
  let f := fun p : Table m => (history p s h).takeWhile moving
  rw [← l,← List.length_map (f:=f) (as:=u)]
  apply Pool.length_le (List.Pairwise.filter _ (through_distinct _ _))
  intro w e
  obtain ⟨b,v⟩ := List.mem_filter.mp e
  obtain ⟨i,a,r⟩ := through_mem.mp b
  obtain ⟨p,y⟩ := accepted_by r v
  obtain ⟨q,t⟩ := (verdict_iff _ _ _).mp y
  rw [(member r).1] at q t
  exact List.mem_map.mpr ⟨p,g p,(cut p s t a).trans q.symm⟩

theorem single_bound (s : State m) (h : Nat) :
    ((batch s.pc h).filter (enabled s m s.pc)).length≤Pool.choices m^(m+1) := by
  apply Nat.le_trans _ (batch_bound s h)
  cases h with
  | zero => exact Nat.le_refl _
  | succ h => rw [through,List.filter_append,List.length_append];omega

theorem last_depth (s : State m) :
    ∃ k, ∀ h, k≤h → (batch s.pc h).filter (enabled s m s.pc)=[] := by
  obtain ⟨k,f⟩ := exhausted s
  refine ⟨k,?_⟩
  intro h l
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w e
  obtain ⟨g,b⟩ := List.mem_filter.mp e
  obtain ⟨p,y⟩ := accepted_by g b
  have v := Global.epoch_succ m h
  obtain ⟨a,d,_⟩ := Global.unique_time v
  have pos := Global.positive m
  have j : h+1≤Global.release m h := Nat.le_mul_of_pos_right _ pos
  refine f (Global.epoch m h) (by omega) ⟨p,(Global.report_iff _ _ _).mpr ⟨d,?_⟩⟩
  rw [a]
  exact (batch_eval _ _ _).mp (List.any_eq_true.mpr ⟨w,g,y⟩)

end Rule30.Two.Reach.First.Resident
