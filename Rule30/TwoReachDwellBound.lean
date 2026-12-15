import Rule30.TwoReachDwellLimit

/-!
The finite-support caveat is structural. Given any left exterior radius
for the dense row, a finite procedure decides whether the source halts.
At most P(M) occupied stages leave a guaranteed empty interval among
P(M)+1 disjoint intervals. Once the near field spans both the proposed
exterior and an earlier prefix's whole influence, an empty interval
certifies that this prefix followed by zeros is the exact infinite row.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (State Table)
open Feedback.Five.Serial (Input)
variable {m n r a : Nat} {p : Table m} {s : State m}

/-- Equality in a long enough interval forces a truly empty suffix. -/
theorem certificate {f : Input} {k : Nat} (e : Exterior (Dense.row f 4) r)
    (lo : r≤57*k) (hi : 939+633*n≤57*k)
    (quiet : ∀ j, n≤j → j<k → f j=false) : Silent f n := by
  have eq : Dense.row f 4=Dense.row (trim f n) 4 := by
    funext i
    by_cases h : -57*(k:Int)≤i
    · apply same_band _ i h
      intro j u
      unfold trim
      split
      · rfl
      exact quiet _ (by omega) u
    rw [e i (by omega),silent_tail (trimmed f n) i (by omega)]
  intro j l
  rw [← Dense.launch f 4 j,eq,Dense.launch,trimmed f n j l]

def skip (a : Nat) := 17+12*Flow.count stages a

def advance (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => advance (skip a) k

theorem skip_lt (a : Nat) : a<skip a := by
  have := Flow.bound stages a
  unfold skip;omega

theorem advance_le (a k : Nat) : a≤advance a k := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.le_of_lt (skip_lt a)) (ih _)

private theorem gap (s : State m) (a k : Nat) (u : List Nat) (len : u.length=k)
    (cover : ∀ t, a<t → possible s t → t∈u) :
    ∃ b, a≤b ∧ b≤advance a k ∧ ∀ t, b<t → t≤skip b → ¬possible s t := by
  induction k generalizing a u with
  | zero =>
    refine ⟨a,Nat.le_refl _,Nat.le_refl _,?_⟩
    intro t l _ g
    have := List.length_pos_of_mem (cover t l g)
    omega
  | succ k ih =>
    by_cases e : ∃ j, a<j ∧ j≤skip a ∧ possible s j
    · obtain ⟨j,l,h,g⟩ := e
      have v : (u.erase j).length=k := by
        rw [List.length_erase_of_mem (cover j l g),len];omega
      obtain ⟨b,w⟩ := ih (skip a) (u.erase j) v (by
        intro t d f
        rw [List.mem_erase_of_ne (by omega)]
        exact cover t (by omega) f)
      exact ⟨b,by have := w.1;omega,w.2⟩
    exact ⟨a,Nat.le_refl _,advance_le _ _,fun t h l f => e ⟨t,h,l,f⟩⟩

/-- The iterate count depends only on table dimension. -/
def bound (m r : Nat) := advance (r/57) (Pool.choices m^(m+1))

theorem cutoff (e : Exterior (row p s) r) :
    Silent (feed p s) (Flow.count stages (bound m r)) := by
  obtain ⟨u,l,g⟩ := dates s
  obtain ⟨b,h,v,w⟩ := gap s (r/57) _ u l (fun t _ => g t)
  have z : Silent (feed p s) (Flow.count stages b) := by
    apply certificate (k:=Flow.count stages (skip b)) e
    · have := Flow.bound stages (skip b)
      have := skip_lt b
      omega
    · have := Flow.bound stages (skip b)
      unfold skip at *
      omega
    exact quiet_interval p s w
  have f : Flow.count stages b≤Flow.count stages (bound m r) := by
    obtain ⟨d,a⟩ := Flow.later stages v
    unfold Flow.count bound
    rw [a,List.length_append]
    omega
  exact fun j k => z j (Nat.le_trans f k)

def check (p : Table m) (s : State m) (r : Nat) :=
  !(run (row p s) (tick (bound m r)) (site (bound m r)))

/-- Any effective upper bound on this exterior would give a total
decision procedure on that family, including the negative cases. -/
theorem check_iff (e : Exterior (row p s) r) :
    check p s r=true ↔ Halts (step p) (stopped p) s := by
  rw [check,Bool.not_eq_true',decided (cutoff e)]

theorem patch_check (e : (patch p s r).row []=row p s) :
    check p s (reach r)=true ↔ Halts (step p) (stopped p) s := by
  apply check_iff
  rw [← e]
  intro i h
  rw [Encoding.row,if_pos (show i<(patch p s r).start [] from h),Feedback.Five.Dwell.profile,if_pos (by unfold reach at h;omega),
    Recurrent.ground,if_pos (by unfold reach at h;omega)]
  simp only [patch,Feedback.patch,Period.read,Feedback.period,List.length_ofFn,
    List.get_eq_getElem,List.getElem_ofFn,reach]
  congr 1
  unfold reach at h
  omega

end Rule30.Two.Reach.First.Resident
