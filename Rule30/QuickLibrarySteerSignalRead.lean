import Rule30.QuickLibrarySteerHeard

/-!
Changing one data bit at physical site 183 changes the twenty-fourth
decision at physical site 69. One run reports back and the other
remains silent for all time.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Signal.Deep

def trial (b : Bool) := if b then 0x47899649282e86f000000001c5b8 ^^^ (2^134) else 0x47899649282e86f000000001c5b8
def pair (b : Bool) := seed 19 (trial b)

theorem one_site (i : Int) :
    pair true i=(pair false i ^^ decide (i=183)) := by
  by_cases lt : i<49
  · rw [decide_eq_false (by omega : ¬i=183),Bool.xor_false]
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

theorem beforeTurn (b : Bool) : live (trial b) 23 :=
  live_of_waits (by cases b <;> decide +kernel)

theorem decision (b : Bool) :
    run (pair b) 264 69=(!b) ∧ ∀ t<264, ¬ reports (run (pair b) t) := by
  obtain ⟨h,quiet⟩ := (prepared 19 _).passes (by decide) (beforeTurn b)
  constructor
  · have eq : trigger (word (trial b) 23)=(!b) := by cases b <;> decide +kernel
    rw [←eq,show (264:Nat)=11*23+11 by decide,pair,run_add]
    exact h.decision
  intro t ht
  by_cases early : t<11*23
  · exact quiet _ early
  rw [pair,show t=11*23+(t-11*23) by omega,run_add]
  exact h.quiet (by decide) (by omega)

theorem arrives : heard (pair false) := by
  apply (exactSignal (prepared 19 _) (by decide)).mpr
  exact ⟨23,by change trigger (word (trial false) 23)=true; decide +kernel⟩

theorem silent : ¬ heard (pair true) := by
  rintro ⟨t,e⟩
  have l := beforeTurn true
  have initial := prepared 19 (trial true)
  have ge := afterDecision initial (by decide) l e
  have next := (initial.passes (by decide) l).1
  have forever := escape (w:=word (trial true) 23) (by decide +kernel)
  apply forever
  apply (exactSignal next (by omega)).mp
  refine ⟨t-11*23,(delay _ _).mp ?_⟩
  rw [show 11*23+(t-11*23)=t by omega]
  exact e

end Rule30.Quick.Seven.Library.Steer.Motor.Signal.Deep
