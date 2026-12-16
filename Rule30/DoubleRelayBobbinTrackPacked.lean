import Rule30.DoubleRelayBobbinTrackPackedLane
import Rule30.DoubleRelayBobbinTrackPackedShape

/-! Every synchronized pass has a legal trace regardless of the extra
padding. On each nonhalting pass, shadows still name the next real letter
after expansion. Only the real letter advances the lane. -/
namespace Rule30.DoubleRelay.Bobbin.Track

set_option Elab.async false
variable {α : Type}

private theorem suffix_trace (c : Controller α) (ex : Extra α)
    (ne : ∀ x b, c.kind x ≠ .halt → c.output b x ≠ [])
    {b w v} (p : Packed b w v) (k : Kind) (s : ∀ x ∈ w, c.kind x = k)
    (l : Lane) (h : SuffixLane c k b l w) :
    ∃ t, Trace c ex l v t ∧ (k ≠ .halt → Packed b (suffixWord c k l w) t) := by
  induction p generalizing l with
  | done =>
    refine ⟨_, .last (suffix_end h), fun _ => ?_⟩
    rw [suffix_empty]
    exact pLast c ex l
  | guard _ ih =>
    obtain ⟨t, run, a⟩ := ih s l h
    have e : legal c l .guard := by
      rcases suffix_end h with rfl|rfl|rfl <;> rfl
    refine ⟨_, .cons e run, fun nk => ?_⟩
    have u := a nk
    rw [suffix_empty] at u ⊢
    exact pGuard u
  | junk _ ih =>
    obtain ⟨t, run, a⟩ := ih s l h
    exact ⟨_, .cons (s := .junk) rfl run, fun nk => pJunk (a nk)⟩
  | @shadow b x w v _ ih =>
    obtain ⟨t, run, a⟩ := ih s l h
    have u := s x (by simp)
    obtain ⟨_, ok, _, f⟩ := suffix_cons u h
    refine ⟨_, .cons ok run, fun nk => ?_⟩
    have g := a nk
    obtain ⟨y,ys,e⟩ := List.exists_cons_of_ne_nil
      (ne x (signal c l x) (by rw [u]; exact nk))
    rw [f nk, e] at g ⊢
    exact pShadow e g
  | @cell b x w v _ ih =>
    have u := s x (by simp)
    obtain ⟨ok, _, nextLane, f⟩ := suffix_cons u h
    obtain ⟨t, run, a⟩ := ih (fun i hi => s i (by simp [hi])) _ nextLane
    refine ⟨_, .cons ok run, fun nk => ?_⟩
    obtain ⟨y,ys,e⟩ := List.exists_cons_of_ne_nil
      (ne x (signal c l x) (by rw [u]; exact nk))
    rw [f nk, e]
    exact pCell e (a nk)

theorem trace (c : Controller α) (ex : Extra α)
    (ne : ∀ x b, c.kind x ≠ .halt → c.output b x ≠ []) {w v}
    (hw : Ready c w) (hv : Packed true w v) :
    ∃ t, Trace c ex (entry c w) v t ∧
      (kind c w ≠ .halt → Packed true (step c w) t) := by
  obtain ⟨t, run, a⟩ := suffix_trace c ex ne hv _ hw.2.1 _ (suffix_entry hw)
  rw [suffix_step] at a
  exact ⟨t, run, a⟩

end Rule30.DoubleRelay.Bobbin.Track
