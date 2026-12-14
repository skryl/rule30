import Rule30.TransitJunctionHeader

/-!
Detect exactly the instruction boundaries from the moving row.
A finite test on the tag and the cells above D works at every tick,
including before the first and between any two later observations.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train)

private theorem power {k m : Nat} (h : ¬2^(k+1) ∣ m) :
    ∃ n b, m*n=2^k*(2*b+1) := by
  have pos : 0<m := by
    by_cases z : m=0
    · exact False.elim (h (by rw [z];exact Nat.dvd_zero _))
    omega
  obtain ⟨l,b,u⟩ := decompose m pos
  have le : l≤k := by
    by_cases low : l≤k
    · exact low
    apply False.elim
    apply h
    refine ⟨2^(l-(k+1))*(2*b+1),?_⟩
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega),u]
  exact ⟨2^(k-l),b,by rw [u,Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le le]⟩

theorem shortest (f : Test) (i : Nat) (hi : 0<i) (t : Nat) :
    Matches (frame (header f) t) (header f) ((engine f).ray i) ↔ clock i ∣ t := by
  cases i with
  | zero => omega
  | succ i =>
    constructor
    · intro h
      apply Classical.byContradiction
      intro bad
      have c : clock (i+1)=2^(3+i+1) := by
        rw [clock,Nat.add_assoc,Nat.pow_add _ 3] <;> rfl
      rw [c] at bad
      obtain ⟨n,b,u⟩ := power bad
      have p := (engine f).increasing (show i<i+1 by omega)
      have lt : (engine f).ray (i+1)<(engine f).ray i := by unfold Train.ray;omega
      have a := h.times n _ lt
      rw [u,Nat.pow_add,show 2^3=8 by decide,Nat.mul_assoc] at a
      change (engine f).phase (2^i*(2*b+1)) ((engine f).ray i)=
        (engine f).seed ((engine f).ray i) at a
      have q := ((engine f).bounds i).1
      rw [Train.value,(engine f).start.2 _ (by unfold Train.ray;omega),
        decide_eq_true (show (2*b+1)%2=1 by omega)] at a
      contradiction
    rintro ⟨m,rfl⟩
    have b : Matches (frame (header f) (clock (i+1))) (header f) ((engine f).ray (i+1)) :=
      (rays (engine f) (i+1)).2
    exact b.times m

/-- Inspect exactly the cells from ray 6 down through the cell just
above D. The candidate program itself determines the location of D. -/
def mark (i : Nat) (x : Row) :=
  let f := program x
  Valid x ∧ ∀ n : Fin (6-(engine f).ray i).toNat, x (6-↑n.val)=header f (6-↑n.val)

instance (i : Nat) (x : Row) : Decidable (mark i x) := by unfold mark;infer_instance

theorem boundary (f : Test) (i : Nat) (hi : 0<i) (t : Nat) :
    mark i (frame (header f) t) ↔ clock i ∣ t := by
  constructor
  · intro h
    have a := authentic f t h.1
    have z := h.2
    rw [a] at z
    apply (shortest f i hi t).mp
    intro k l
    by_cases u : 6<k
    · have d : Matches (frame (header f) 1) (header f) 6 := by
        intro j v
        change localRule (header f (j+1-1)) (header f (j+1)) (header f (j+1+1))=_
        rw [Int.add_sub_cancel,header_stop f (j+1) (by omega),header_stop f (j+1+1) (by omega)]
        simp [localRule]
      simpa only [Nat.one_mul] using d.times t k u
    have u' := z ⟨(6-k).toNat,by omega⟩
    simpa only [Int.toNat_of_nonneg (show 0≤6-k by omega),show 6-(6-k)=k by omega] using u'
  rintro ⟨n,rfl⟩
  have p : program (frame (header f) (clock i*n))=f := by
    have q := known f i (State.number f n)
    rw [seed,encode,State.complete_rank,time] at q
    exact q
  rw [mark,Valid,p]
  have a := ((shortest f i hi _).2 (Nat.dvd_mul_right _ n))
  have neg : (engine f).ray i<0 := by
    have q := ((engine f).bounds i).1
    rw [Train.ray,show (engine f).site=0 by rfl]
    omega
  exact ⟨⟨a 0 (by omega),a 5 (by omega),a 6 (by omega)⟩,fun _ => a _ (by omega)⟩

theorem exact_marker (f : Test) (i : Nat) (hi : 0<i) (q : State) (t : Nat) :
    mark i (frame (seed f i q) t) ↔ clock i ∣ t := by
  rw [seed,encode,time,← add,show (engine f).seed=header f by rfl,boundary f i hi,
    ← Nat.dvd_add_iff_right (Nat.dvd_mul_right _ (q.rank f))]

end Rule30.Transit.Junction
