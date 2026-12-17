import Rule30.LampSteerTable

/-! Lift a checked computation to the entire orbit. In particular an
escape is a proof of silence forever, including events that could start
before the final pass and end after it. -/
namespace Rule30.LampSteer
open Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false

variable {u : Row} {j : Int} {w n : Nat} {b : Bool}

theorem scanned {f : Nat → Bool} (h : scan f n w = true) :
    live w n ∧ f (word w n) = true := by
  induction n generalizing w with
  | zero =>
    refine ⟨?_,h⟩
    intro k hk
    omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨a,c⟩ := ih h.2
    refine ⟨?_,c⟩
    intro k hk
    cases k with
    | zero =>
      change ¬trigger w=true
      rw [h.1]
      decide
    | succ k => exact a k (by omega)

theorem later (h : Ready u j w) (far : 19≤j) (l : live w n) :
    heard u ↔ heard (run u (11*n)) := by
  constructor
  · rintro ⟨t,e⟩
    have bound := afterDecision h far l e
    refine ⟨t-11*n,(delay _ _).mp ?_⟩
    rwa [show 11*n+(t-11*n)=t by omega]
  rintro ⟨t,e⟩
  exact ⟨11*n+t,(delay _ _).mpr e⟩

theorem exactReach (h : Ready u j w) (far : 19≤j) (r : reaches w n b=true) :
    heard u ↔ b=true := by
  obtain ⟨l,d⟩ := scanned r
  cases b
  · rw [later h far l,exactSignal (h.passes far l).1 (by omega)]
    have never : ¬ Halts advance done (word w n) := escape (of_decide_eq_true d)
    simp [never]
  have halt : Halts advance done w := ⟨n,d⟩
  simp [exactSignal h far,halt]

theorem endpoint (h : Ready u j w) (far : 19≤j) (r : reaches w n b=true) :
    run u (11*n+11) (j+↑n+27) = b ∧
    (b = false → word w n % 4 = 2) ∧
    (∀ t<11*n, ¬reports (run u t)) ∧
    (∀ t, matchAt u t → 11*n+11 ≤ t+11) := by
  obtain ⟨l,d⟩ := scanned r
  obtain ⟨ready,early⟩ := h.passes far l
  refine ⟨?_,?_,early,fun _ e => afterDecision h far l e⟩
  · rw [run_add,ready.decision]
    cases b
    · apply Bool.eq_false_iff.mpr
      intro e
      have no := escape (w:=word w n) (of_decide_eq_true d)
      exact no ⟨0,e⟩
    exact d
  intro e
  subst b
  exact of_decide_eq_true d

end Rule30.LampSteer
