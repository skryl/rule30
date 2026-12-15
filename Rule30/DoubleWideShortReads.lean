import Rule30.DoubleWideShortCode

/-!
Adaptive site-zero observations. A query chooses any one of nine
offsets. Its answer can change every subsequent choice. A fixed
support is the special case in which one set of positions suffices
for all windows.
-/
namespace Rule30.Double.Wide

abbrev Trace := Fin 9 → Bool

/-- A decision tree of depth at most k. A lower bound in this model
also applies when the readings are required in chronological order. -/
inductive Reads : Nat → (Trace → Nat) → Prop
  | answer (k v : Nat) : Reads k (fun _ => v)
  | ask {k : Nat} (i : Fin 9) (f : Bool → Trace → Nat)
      (h : ∀ b, Reads k (f b)) : Reads (k+1) (fun x => f (x i) x)

def inspect (a : Trace) := six (a 8) (a 7) (a 6)
    (a (if a 7 && a 6 then 3 else 5)) (a 4) (a 0)

theorem inspect_eq (a : Nat → Bool) : inspect (fun i => a i.val)=short a := by
  unfold inspect short pick
  change six (a 8) (a 7) (a 6) (a (if a 7 && a 6 then (3:Fin 9) else 5).val) (a 4) (a 0)=_
  split <;> rfl

/-- The tree visits 8,7,6 and then either 4,3,0 or 5,4,0.
All paths use increasing physical time. -/
theorem inspect_six : Reads 6 inspect := by
  refine Reads.ask 8 (fun a x => six a (x 7) (x 6)
    (x (if x 7 && x 6 then 3 else 5)) (x 4) (x 0)) ?_
  intro a
  refine Reads.ask 7 (fun b x => six a b (x 6)
    (x (if b && x 6 then 3 else 5)) (x 4) (x 0)) ?_
  intro b
  refine Reads.ask 6 (fun c x => six a b c
    (x (if b && c then 3 else 5)) (x 4) (x 0)) ?_
  intro c
  by_cases h : (b && c)=true
  · simp only [if_pos h]
    exact Reads.ask 4 (fun d x => six a b c (x 3) d (x 0)) fun d =>
      Reads.ask 3 (fun e x => six a b c e d (x 0)) fun e =>
      Reads.ask 0 (fun f _ => six a b c e d f) fun f => Reads.answer _ _
  simp only [if_neg h]
  exact Reads.ask 5 (fun d x => six a b c d (x 4) (x 0)) fun d =>
    Reads.ask 4 (fun e x => six a b c d e (x 0)) fun e =>
    Reads.ask 0 (fun f _ => six a b c d e f) fun f => Reads.answer _ _

def Uses (p : Trace) (f : Trace → Nat) :=
  ∀ x y, (∀ i, p i=true → x i=y i) → f x=f y

def support (i : Fin 9) := decide (i.val=0 ∨ 3≤i.val)

theorem inspect_seven :
    Uses support inspect ∧ (List.finRange 9).countP support=7 := by
  refine ⟨?_,by decide⟩
  intro x y h
  unfold inspect
  rw [h 8 (by decide),h 7 (by decide),h 6 (by decide),h 4 (by decide),h 0 (by decide)]
  split
  · rw [h 3 (by decide)]
  rw [h 5 (by decide)]

private theorem added (p : Trace) (i : Fin 9) (l : List (Fin 9)) (h : l.Nodup) :
    l.countP (fun j => decide (i=j) || p j)≤l.countP p+1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.countP_cons,List.countP_cons]
    by_cases e : i=a
    · subst a
      have s : l.countP (fun j => decide (i=j) || p j)=l.countP p := by
        apply List.countP_congr
        intro j hj
        have n : i≠j := by intro g;rw [g] at h;exact h.1 hj
        simp [n]
      rw [s,decide_eq_true rfl,Bool.true_or,if_pos rfl]
      omega
    rw [decide_eq_false e,Bool.false_or]
    have := ih h.2
    omega

/-- On each particular input at most k observed positions certify
the answer. Other inputs may use different sets of positions. -/
theorem Reads.path {k : Nat} {f : Trace → Nat} (h : Reads k f) (x : Trace) :
    ∃ p : Trace, (List.finRange 9).countP p≤k ∧
      ∀ y, (∀ i, p i=true → x i=y i) → f x=f y := by
  induction h with
  | answer k v =>
    exact ⟨fun _ => false,by simp,fun _ _ => rfl⟩
  | @ask k i f _ ih =>
    obtain ⟨p,l,r⟩ := ih (x i)
    refine ⟨fun j => decide (i=j) || p j,?_,?_⟩
    · exact Nat.le_trans (added p i _ (by decide)) (Nat.succ_le_succ l)
    intro y e
    have a := e i (by simp)
    change f (x i) x=f (y i) y
    rw [← a]
    exact r y (fun j hj => e j (by simp [hj]))

end Rule30.Double.Wide
