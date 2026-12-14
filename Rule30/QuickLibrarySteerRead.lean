import Rule30.QuickLibrarySteerEncode

/-!
Changing one data bit at physical site 162 changes the nineteenth
decision at physical site 64. One run reports back and the other
remains silent for all time.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor

def trial (b : Bool) := if b then 116152 ^^^ (2^113) else 116152
def pair (b : Bool) := seed 19 (trial b)

theorem one_site (i : Int) :
    pair true i=(pair false i ^^ decide (i=162)) := by
  by_cases lt : i<49
  · rw [decide_eq_false (by omega : ¬i=162),Bool.xor_false]
    by_cases low : i<19
    · rw [pair,pair,(prepared _ _).head.rail _ low,(prepared _ _).head.rail _ low]
    obtain ⟨k,rfl,hk⟩ : ∃ k : Nat, i=19+↑k ∧ k<30 := ⟨(i-19).toNat,by omega,by omega⟩
    rw [pair,pair,←(prepared _ _).head.word _ hk,←(prepared _ _).head.word _ hk]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=19+30+↑k := ⟨(i-49).toNat,by omega⟩
  rw [pair,pair,(prepared _ _).data,(prepared _ _).data]
  simp only [trial,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr (by omega)

private def waits (w : Nat) : Nat → Bool
  | 0 => true
  | n+1 => !trigger w && waits (advance w) n

private theorem live_of_waits {w n : Nat} (h : waits w n=true) : live w n := by
  induction n generalizing w with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [waits,Bool.and_eq_true,Bool.not_eq_true'] at h
    intro k hk
    cases k with
    | zero =>
      change ¬trigger w=true
      rw [h.1]
      decide
    | succ k => exact ih h.2 k (by omega)

theorem eighteen (b : Bool) : live (trial b) 18 :=
  live_of_waits (by cases b <;> decide +kernel)

theorem decision (b : Bool) :
    run (pair b) 209 64=(!b) ∧ ∀ t<209, ¬ reports (run (pair b) t) := by
  obtain ⟨h,quiet⟩ := (prepared 19 _).passes (by decide) (eighteen b)
  constructor
  · have eq : trigger (word (trial b) 18)=(!b) := by cases b <;> decide +kernel
    rw [←eq,show (209:Nat)=11*18+11 by decide,pair,run_add]
    exact h.decision
  intro t ht
  by_cases early : t<11*18
  · exact quiet _ early
  rw [pair,show t=11*18+(t-11*18) by omega,run_add]
  exact h.quiet (by decide) (by omega)

theorem arrives : ∃ t≤481, reports (run (pair false) t) := by
  have h := ((prepared 19 _).passes (by decide) (eighteen false)).1
  have on : done (word (trial false) 18) := by unfold done; decide +kernel
  obtain ⟨u,hu,e⟩ := h.fires (by decide) on
  refine ⟨11*18+u,?_,?_⟩
  · change u≤283 at hu
    omega
  rwa [pair,run_add]

theorem silent : ¬ detects (pair true) := by
  intro event
  obtain ⟨t,e⟩ := event
  obtain ⟨h,q⟩ := (prepared 19 _).passes (by decide) (eighteen true)
  have ge : 11*18≤t := Nat.le_of_not_gt (fun early => q _ early e)
  have forever := escape (w:=word (trial true) 18) (by decide +kernel)
  apply forever
  apply (correct h (by decide)).mpr
  refine ⟨t-11*18,?_⟩
  rw [←run_add,Nat.add_sub_of_le ge]
  exact e

end Rule30.Quick.Seven.Library.Steer.Motor
