import Rule30.CouplerReed

/-! Seven westward links lead to one stationary sample. Only the
column history is supplied to either observer. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)

variable {x y : Row} {T k p t : Nat}

private theorem conflict (a : Prepared x T) (r : report x t)
    (e : run x (T+(t-T)) (-287)=run x (T+(t-T-13)) (-287)) : False := by
  have := a t r
  rw [show T+(t-T)=t by omega,show T+(t-T-13)=t-13 by omega,r.2.2.2.1,r.2.2.2.2] at e
  contradiction

theorem quiet (a : Prepared x T) (l : Lower (run x T) 0 p)
    (q : Off (run x T) 0) (t : Nat) : ¬report x t ∧ ¬word x t := by
  have f : ¬report x t := by
    intro r
    apply conflict a r
    rw [run_add,run_add x T]
    have := a t r
    apply Classical.byContradiction
    intro e
    apply repeats l q 7
    exact ⟨t-T-13,by rw [show t-T-13+13=t-T by omega];exact e⟩
  exact ⟨f,fun w => f (contains w)⟩

set_option maxRecDepth 6000 in
theorem first (a : Prepared x T) (h : trace y 0 p k) (b : Pulse (run y k) 0)
    (l : 0<k) (f : p+k=76)
    (g : ∀u≤k+904, run x (T+u) (-287)=run y u (-287)) :
    Onset (report x) (T+(k+904)) ∧ Onset (word x) (T+(k+904)) := by
  obtain ⟨u,w⟩ := deliver h b 7
  have r : Lower y (-287) (p+7) := downstream (h.1 0 l).1 7
  have m := missing r u w (by omega) (by omega)
  have z : word x (T+(k+904)) := by
    refine ⟨by omega,?_,?_⟩
    · intro i c
      rw [show T+(k+904)-637+i=T+(k+267+i) by omega,g _ (by omega),
          (rhythm r (k+267+i) (fun j e => u.2 j (by omega))).current,
          clock,clock,show (p+7+(k+267+i))%13=(12+i)%13 by omega]
    rw [g _ (by omega)]
    exact m.2.2.1
  have e : ∀t<T+(k+904), ¬report x t := by
    intro t yv h
    have := a t h
    apply conflict a h
    rw [g _ (by omega),g _ (by omega)]
    have v := m.2.2.2 (t-T-13) (by omega)
    rwa [show t-T-13+13=t-T by omega] at v
  exact ⟨⟨contains z,e⟩,z,fun t l s => e t l (contains s)⟩

end Rule30.Coupler.Reed
