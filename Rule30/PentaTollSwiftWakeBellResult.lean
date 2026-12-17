import Rule30.PentaTollSwiftWakeBellInstall

/-!
The same fixed four-site comparison for all inputs, all delay
parameters and both comparison choices. Reports recur on every
positive branch. Their first date is determined by the computed
gate, with no timing test in the detector.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
set_option Elab.async false
set_option maxHeartbeats 1800000

def Reports (x : Nat → Row) (first : Nat) :=
  (∀ t,t<first → ¬alarm (x t) 0) ∧ alarm (x first) 0 ∧
    ∀ t,first≤t → ∃ u,t≤u ∧ u+first≤2*t ∧ alarm (x u) 0

def Result (x : Nat → Row) (n j : Nat) :=
  if j=0 then ∀ t,¬alarm (x t) 0 else Reports x (distance n+j)

theorem detected (n : Nat) (a b f : Bool) :
    Result (shot n a b f) n (route a b f) := by
  have v := classified a b f
  rw [Result]
  split
  next e =>
    rw [Routed,if_pos e] at v
    intro t
    by_cases l : t<10
    · exact earlier n a b f t l
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 10≤t by omega)
    rw [station,v]
    exact silent _ _
  next e =>
    obtain ⟨s,l,g⟩ := launches a b f e
    have z := room n
    obtain ⟨r,u,w⟩ := g.schedule (show s≤base n by omega)
    refine ⟨fun t p => ?_,?_,fun t p => ?_⟩
    · by_cases q : t<10
      · exact earlier n a b f t q
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 10≤t by omega)
      rw [station]
      exact r _ (by omega)
    · rw [show distance n+route a b f=10+(base n+route a b f) by omega,station]
      exact u
    obtain ⟨m,q,c,h⟩ := w (t-10) (by omega)
    exact ⟨10+m,by omega,by omega,(station _ _ _ _ _).mpr h⟩

theorem actual (n : Nat) (a b : Bool) :
    Result (run (install n a b)) n (route a b false) := by
  have z : shot n a b false=run (install n a b) := funext (ordinary _ _ _)
  rw [←z]
  exact detected _ _ _ _

theorem quietInput (n t : Nat) : ¬alarm (run (install n false false) t) 0 :=
  actual n false false t

theorem earlyInput (n : Nat) :
    Reports (run (install n false true)) (distance n+8) := actual n false true

theorem lateInput (n : Nat) (b : Bool) :
    Reports (run (install n true b)) (distance n+16) := by
  cases b
  · exact actual n true false
  exact actual n true true

theorem generatedOn (n : Nat) :
    Reports (shot n false false true) (distance n+8) := detected n false false true

theorem generatedLate (n : Nat) :
    Reports (shot n false true true) (distance n+16) := detected n false true true

theorem generatedEarly (n : Nat) (b : Bool) :
    Reports (shot n true b true) (distance n+8) := by
  cases b
  · exact detected n true false true
  exact detected n true true true

theorem eventually (n : Nat) (a b : Bool) :
    (∀ lo,∃ t,lo≤t ∧ alarm (run (install n a b) t) 0) ↔ (a || b)=true := by
  constructor
  · intro h
    obtain ⟨t,_,g⟩ := h 0
    apply (existence _ _).mp
    intro e
    have v := actual n a b
    rw [Result,if_pos e] at v
    exact v t g
  intro h lo
  have v := actual n a b
  rw [Result,if_neg ((existence _ _).mpr h)] at v
  obtain ⟨u,l,_,g⟩ := v.2.2 (distance n+route a b false+lo) (by omega)
  exact ⟨u,by omega,g⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
