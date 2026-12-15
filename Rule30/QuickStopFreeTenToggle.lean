import Rule30.QuickStopFreeTenHistory

/-! For any eligible sample the first discrepancy of the two
site-3 traces is exactly 32 ticks after the edit. This applies
even if the ordinary orbit never breaks. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Ten
open Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor (Duet.edit)

variable {x : Row} {k : Nat}

private theorem high {y : Row} (h : Loss y 32) :
    run y 32 3=true :=
  ((h.2.1 32).mpr rfl).2.2.2.2.2

private theorem lowAt : idle 32=false := by decide +kernel

private theorem ordinary (a : Primed x) :
    (∀ t<32,run x t 3=idle t) ∧ run x 32 3=quick x := by
  cases w : quick x with
  | false =>
    exact ⟨fun _ h => wait a w _ (by omega),(wait a w 32 (by decide)).trans lowAt⟩
  | true =>
    exact ⟨(fastOrdinary a w).1,high (fastOrdinary a w)⟩

private theorem changed (a : Primed x) :
    run (change x) 32 3=(!quick x) ∧
    (quick x=false → Loss (change x) 32) ∧
    (quick x=true → ∃ d,(d=54 ∨ d=76 ∨ d=98) ∧ Loss (change x) d) := by
  refine ⟨?_,fast a,late a⟩
  cases w : quick x with
  | false => exact high (fast a w)
  | true =>
    obtain ⟨d,b,v⟩ := late a w
    exact (v.1 32 (by omega)).trans lowAt

theorem postpone (a : Primed x) (p : First (issued x) k) (l : 0<k) :
    Loss x (11*k+32) ∧
    ∃ d,(d=54 ∨ d=76 ∨ d=98) ∧ Break (trace x k) (11*k+d) := by
  have v := (later a p.2 l).2
  have w := launch p
  have b : choice x k=2 := by split at v <;> omega
  have c : quick (run x (11*k))=true := decide_eq_true b
  obtain ⟨d,y,g⟩ := late (a.visit p.2) c
  exact ⟨loss a p (by rw [arrival,b];omega),d,y,receipt a p.2 (by omega) g⟩

theorem missed (a : Primed x) (p : ∀ j<k,issued x j=false) (m : issued x k=false) :
    Break (trace x k) (11*k+32) := by
  simp [issued] at m
  have v : quick (run x (11*k))=false := by
    change decide (choice x k=2)=false
    rw [m];decide
  exact receipt a p (Nat.le_refl _) (fast (a.visit p) v)

theorem permanent (a : Primed x) (p : Port.Queue.Stable x) (k : Nat) :
    Break (trace x k) (11*k+32) := by
  have s : recovers x := by
    refine ⟨0,fun t _ => ?_⟩
    rw [p,p,idle,idle,show (t+11)%11=t%11 by omega]
  have b (j : Nat) : issued x j=false :=
    Bool.eq_false_iff.mpr (fun g => a.exact.1.mpr ⟨_,g⟩ s)
  exact missed a (fun j _ => b j) (b k)

theorem crossover (a : Primed x) (p : ∀ j<k,issued x j=false) :
    (∀ t<11*k+32,run x t 3=trace x k t 3) ∧
    run x (11*k+32) 3=quick (run x (11*k)) ∧
    trace x k (11*k+32) 3=(!quick (run x (11*k))) ∧
    ∃ d,(d=32 ∨ d=54 ∨ d=76 ∨ d=98) ∧
      (d=32 ↔ quick (run x (11*k))=false) ∧ Break (trace x k) (11*k+d) := by
  have q := a.visit p
  obtain ⟨v,b⟩ := ordinary q
  obtain ⟨u,r,w⟩ := changed q
  have g : ∃ d,(d=32 ∨ d=54 ∨ d=76 ∨ d=98) ∧
      (d=32 ↔ quick (run x (11*k))=false) ∧ Break (trace x k) (11*k+d) := by
    cases e : quick (run x (11*k)) with
    | false =>
      exact ⟨32,Or.inl rfl,by simp,receipt a p (Nat.le_refl _) (r e)⟩
    | true =>
      obtain ⟨d,h,c⟩ := w e
      exact ⟨d,Or.inr h,by simp;omega,receipt a p (by omega) c⟩
  refine ⟨?_,by rw [run_add];exact b,?_,g⟩
  · intro t l
    by_cases e : t<11*k
    · rw [trace,Duet.edit,if_pos e]
    obtain ⟨d,h,_,f⟩ := g
    rw [f.1 _ (by omega)]
    have y := v (t-11*k) (by omega)
    rw [←run_add,show 11*k+(t-11*k)=t by omega,idle,show (t-11*k)%11=t%11 by omega] at y
    exact y
  rw [after _ (by omega),show 11*k+32-11*k=32 by omega]
  exact u

end Rule30.Quick.Stop.Free.Port.Map.Ten
