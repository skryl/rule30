import Rule30.TwoReachFirst

/-!
A prefix ending at its first halt can be extended by waits to any
larger length. Cutting the first wait from a full history recovers
that prefix. Consequently the quadratic pool bound applies to the
sum of all first-HALT batches through H, without an extra factor H.
-/
namespace Rule30.Two.Reach.First
open Ray (Label Table State)
open Paths (Path history)
variable {m k h : Nat} {q : Label m} {w : Path m}

theorem through_mem : w∈through q h ↔ ∃ i, i≤h ∧ w∈batch q i := by
  induction h with
  | zero => simp [through]
  | succ h ih =>
    rw [through,List.mem_append,ih]
    constructor
    · rintro (⟨i,l,u⟩|v)
      · exact ⟨i,by omega,u⟩
      exact ⟨h+1,by omega,v⟩
    rintro ⟨i,l,u⟩
    by_cases e : i=h+1
    · exact Or.inr (e ▸ u)
    exact Or.inl ⟨i,by omega,u⟩

theorem through_distinct (q : Label m) (h : Nat) : (through q h).Nodup := by
  have d (i : Nat) : (batch q i).Nodup := List.Pairwise.filter _ (Pool.distinct _ _)
  induction h with
  | zero => exact d 0
  | succ h ih =>
    rw [through,List.Nodup,List.pairwise_append]
    refine ⟨ih,d _,?_⟩
    rintro a u b v rfl
    obtain ⟨i,l,f⟩ := through_mem.mp u
    have g := (member f).1
    have r := (member v).1
    omega

theorem early (p : Table m) (s : State m) (h : Nat) :
    (∃ i, i≤h ∧ atStep p s i) ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  constructor
  · rintro ⟨i,l,g⟩
    exact ⟨i,l,g.1⟩
  induction h with
  | zero =>
    rintro ⟨i,l,g⟩
    exact ⟨i,l,g,fun _ r => by omega⟩
  | succ h ih =>
    rintro ⟨i,l,g⟩
    by_cases v : ∃ j, j≤h ∧ stopped p (iterateSource (step p) s j)
    · obtain ⟨j,e,u⟩ := ih v
      exact ⟨j,by omega,u⟩
    exact ⟨i,l,g,fun j e r => v ⟨j,by omega,r⟩⟩

theorem through_eval (p : Table m) (s : State m) (h : Nat) :
    (through s.pc h).any (verdict p s)=true ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [List.any_eq_true,← early]
  constructor
  · rintro ⟨a,u,v⟩
    obtain ⟨i,l,g⟩ := through_mem.mp u
    exact ⟨i,l,(batch_eval _ _ _).mp (List.any_eq_true.mpr ⟨a,g,v⟩)⟩
  rintro ⟨i,l,g⟩
  obtain ⟨u,v⟩ := complete p s g
  exact ⟨_,through_mem.mpr ⟨_,l,u⟩,v⟩

theorem cut (p : Table m) (s : State m) (v : atStep p s k) (l : k≤h) :
    (history p s h).takeWhile moving=history p s k := by
  induction k generalizing s h with
  | zero =>
    cases h with
    | zero => rfl
    | succ h =>
      have e : moving (Paths.chosen p s)=false :=
        Bool.eq_false_iff.mpr fun g => (moving_iff p s).mp g v.1
      simp [history,e]
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      have e : moving (Paths.chosen p s)=true := (moving_iff p s).mpr (v.2 0 (by omega))
      have g : atStep p (step p s) k :=
        ⟨v.1,fun j u => v.2 (j+1) (by omega)⟩
      rw [history,history,List.takeWhile_cons,if_pos e,ih _ g (by omega)]

theorem cumulative (q : Label m) (h : Nat) :
    (through q h).length≤(Pool.pool q h).length := by
  rw [← List.length_map (f:=fun w : Path m => w.takeWhile moving) (as:=Pool.pool q h)]
  apply Pool.length_le (through_distinct q h)
  intro w e
  obtain ⟨i,l,g⟩ := through_mem.mp e
  obtain ⟨p,x,y,v⟩ := witness g
  obtain ⟨r,t⟩ := (verdict_iff _ _ _).mp v
  rw [(member g).1] at r t
  exact List.mem_map.mpr ⟨_,Pool.member_history p ⟨q,x,y⟩ h,
    (cut p ⟨q,x,y⟩ t l).trans r.symm⟩

theorem quadratic (q : Label m) (h : Nat) : (through q h).length≤Pool.cap m h :=
  Nat.le_trans (cumulative _ _) (Pool.pool_bound _ _)

end Rule30.Two.Reach.First
