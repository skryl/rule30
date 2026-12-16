import Rule30.MovingLinkHandoff

/-! Composition lemmas for a renewal at any station. A local check
transports an entire finite eastern condition together with an
unbroken lower half-line and the quiet trace of the old receiver. -/
namespace Rule30.MovingLink
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed

variable {x : Row} {d : Int} {n z m w k t : Nat}

theorem Loaded.take (h : Loaded x d n z) (l : m≤n) (a : agree m z w=true) :
    Loaded x d m w := ⟨h.1,h.2.replace l a⟩

theorem Loaded.rest {k : Nat} (h : Loaded x d n z) (l : k+11≤n)
    (g : inspect sleeps k 3 z=true) :
    trace x d 3 k ∧ Locked (run x k) d (3+k) := by
  obtain ⟨a,y,q,u⟩ := inspected g d
  rw [sleeps,decide_eq_true_eq] at q
  have tr := h.clean (by omega) a
  refine ⟨tr,tr.2,y%2^11,q,?_⟩
  intro i hi
  rw [h.replay _ _ (by omega),u,upper,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and]

/-- The landing word starts with the new 41-cell link at phase three. -/
def lands (m w : Nat) (_ y : Nat) :=
  agree (41+m) y (join 1 41 0xbb3b07397b w)

theorem Loaded.cross (h : Loaded x d n z) (l : k+41+m≤n) (p : k%13=1)
    (g : inspect (lands m w) k 3 z=true) :
    trace x d 3 k ∧ Loaded (run x k) (d+41) m w := by
  obtain ⟨a,y,q,u⟩ := inspected g d
  have tr := h.clean (by omega) a
  have r : Has (run x k) (d+1) (41+m) y := by
    intro i hi
    rw [h.replay _ _ (by omega),u,upper]
  obtain ⟨f,b⟩ := (r.replace (Nat.le_refl _) q).split
  refine ⟨tr,?_,?_⟩
  · intro i
    by_cases v : i<41
    · have w : ∀ i : Fin 41,
          (0xbb3b07397b:Nat).testBit (40-i.val)=ground 3 i.val := by
        decide +kernel
      rw [show d+41-↑i=d+1+↑(40-i:Nat) by omega,←f _ (by omega)]
      exact w ⟨i,v⟩
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=j+41 := ⟨i-41,by omega⟩
    rw [show d+41-↑(j+41:Nat)=d-↑j by omega,(tr.2.phase (u:=4) (by omega)),
      ground,ground,skew]
  rw [show d+41+1=d+1+↑(41:Nat) by omega]
  exact b


theorem pass (h : trace x d 3 t) (n : Nat)
    (v : trace (run x t) (d+41) 3 k)
    (w : Pulse (run (run x t) k) (d+41)) :
    First x (d-41*↑n) (t+(k+129*(n+1))) ∧
      Pulse (run x (t+(k+129*(n+1)))) (d-41*↑n) := by
  have a := deliver v w (n+1)
  rw [show d+41-41*↑(n+1:Nat)=d-41*↑n by omega] at a
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [run_add]
    exact a.1.1
  · intro i l
    by_cases e : i<t
    · exact h.dark n _ e
    rw [show i=t+(i-t) by omega,run_add]
    exact a.1.2 _ (by omega)
  rw [run_add]
  exact a.2

theorem hush (h : trace x d 3 t) (a : Off (run x t) (d+41)) : Off x d := by
  apply h.off
  intro n i
  have e := a (n+1) i
  rwa [show d+41-41*↑(n+1:Nat)=d-41*↑n by omega] at e

end Rule30.MovingLink
