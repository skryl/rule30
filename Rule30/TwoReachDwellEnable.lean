import Rule30.TwoReachFirstGlobalMachine

/-!
The two starting registers enable hypothetical first stops by independent
interval tests. No actual program bit participates in enabling. For fixed
registers and entry, the enabled stages of the common schedule are covered
by at most one date per possible program. This is a counting argument
only. The generator does not know a last enabled date.
-/
namespace Rule30.Two.Reach.First.Resident
open Ray (Label State Table)
open Barrington.Uniform (values)
open Pool (cross cross_mem cross_len)
variable {m n t : Nat}

/-- Both register tests use the candidate's own transcript. -/
def enabled (s : State m) (n : Nat) (q : Label n) (w : Paths.Path n) :=
  let u := Paths.draft (Paths.beginAt q) w
  decide (n=m ∧ q.val=s.pc.val) && Pool.admit true s.x u && Pool.admit false s.y u

def possible (s : State m) (t : Nat) : Prop :=
  ∃ p : Table m, Global.report (values p s) t=true

theorem required (p : Table m) (s : State m) {q : Label n} {w : Paths.Path n}
    (e : Global.flag (values p s) n q w=true) :
    enabled s n q w=true := by
  obtain ⟨l,h⟩ := Global.gate p s e
  subst n
  have d : q=s.pc := Fin.ext h
  subst q
  rw [Global.match_input,verdict,Bool.and_eq_true,Paths.valid,Paths.check,Pool.split_tests,
    Bool.and_eq_true,Bool.and_eq_true] at e
  simp [enabled,e.2.1.2,e.2.2]

theorem realized (s : State m) {q : Label n} {w : Paths.Path n}
    (h : w ∈ Global.batchAt t n q) (e : enabled s n q w=true) :
    possible s t := by
  simp only [enabled,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨rfl,l⟩,x⟩,y⟩ := e
  have d : q=s.pc := Fin.ext l
  subst q
  rw [Global.batchAt] at h
  split at h
  next g =>
    obtain ⟨_,a⟩ := List.mem_filter.mp h
    rw [eligible,Bool.and_eq_true,Pool.possibleRows_iff] at a
    obtain ⟨f,p,r⟩ := a
    refine ⟨p,(Global.report_iff _ _ _).mpr ⟨g,(batch_eval _ _ _).mp ?_⟩⟩
    refine List.any_eq_true.mpr ⟨w,h,?_⟩
    rw [verdict,Paths.valid,Paths.check,Pool.split_tests,r,x,y,f];rfl
  contradiction

private def words {α : Type} (u : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => cross u (words u n) (fun a f => Fin.cases (motive:=fun _ => α) a f)

private theorem words_len {α : Type} (u : List α) (n : Nat) :
    (words u n).length=u.length^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,cross_len,ih,Nat.pow_succ,Nat.mul_comm]

private theorem words_mem {α : Type} {u : List α} (e : ∀ a, a∈u) {n : Nat} (f : Fin n → α) :
    f ∈ words u n := by
  induction n with
  | zero =>
    rw [words,List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have v := cross_mem (fun a t => Fin.cases (motive:=fun _ => α) a t)
      (e (f 0)) (ih (fun i => f i.succ))
    have g : Fin.cases (motive:=fun _ => α) (f 0) (fun i : Fin n => f i.succ)=f := by
      funext i
      exact Fin.cases (by rfl) (fun _ => rfl) i
    dsimp only at v
    rw [g] at v
    exact v

/-- The list here is existential and used only in proofs. -/
theorem dates (s : State m) :
    ∃ u : List Nat, u.length=Pool.choices m^(m+1) ∧ ∀ t, possible s t → t∈u := by
  classical
  have hit (p : Table m) : ∃ k, ∀ t, Global.report (values p s) t=true → t=k := by
    by_cases h : ∃ t, Global.report (values p s) t=true
    · obtain ⟨k,e⟩ := h
      exact ⟨k, fun t f => Global.exclusive p s _ _ f e⟩
    exact ⟨0, fun t f => False.elim (h ⟨t,f⟩)⟩
  refine ⟨(words (Pool.catalog m) (m+1)).map (fun p => Classical.choose (hit p)),?_,?_⟩
  · rw [List.length_map,words_len,Pool.count]
  rintro t ⟨p,e⟩
  exact List.mem_map.mpr ⟨p,words_mem Pool.complete p,(Classical.choose_spec (hit p) t e).symm⟩

theorem exhausted (s : State m) : ∃ k, ∀ t, k≤t → ¬possible s t := by
  obtain ⟨u,l,v⟩ := dates s
  have le (t : Nat) (f : t∈u) : t≤u.sum := by
    clear v l
    induction u with
    | nil => contradiction
    | cons i u ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp f with rfl|g
      · omega
      have := ih g
      omega
  exact ⟨u.sum+1,fun t h e => by have := le t (v t e);omega⟩

end Rule30.Two.Reach.First.Resident
