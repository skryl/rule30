import Rule30.QuickStopCadenceTape

/-! Two eleven-tick periods per command. Every reachable source
state agrees with the corresponding physical row and the first
empty state produces the unique site-3 alarm 32 ticks later. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word before ended)

variable {x : Row} {c : Cfg} {k n : Nat}

theorem Rel.visit (r : Rel n c x) (a : before c k) :
    Rel n (iterateSource CTS.next c k) (run x (22*k)) := by
  induction k generalizing c x with
  | zero => exact r
  | succ k ih =>
    have q := r.step (a 0 (by omega))
    rw [Nat.mul_succ,Nat.add_comm (22*k) 22,run_add]
    exact ih q (fun j l => a (j+1) (by omega))

theorem Rel.clock (r : Rel n c x) (a : before c k) :
    ∀ j<2*k,issued x j=false := by
  intro j l
  have h := r.visit (k:=j/2) (fun i e => a _ (by omega))
  have m := (h.held (a _ (by omega))).2
  rw [issued,choice]
  rcases show 11*j=22*(j/2) ∨ 11*j=22*(j/2)+11 by omega with v|v
  · rw [v,m.1]
    decide
  rw [v,run_add,m.2]
  decide

theorem Rel.stopped (r : Rel n c x) (a : CTS.halted c) : delay x=2 := by
  cases r with
  | done _ _ e => exact e
  | action d => contradiction
  | loop p q => exact False.elim ((transition p _).2.2.2 a)

theorem Rel.finish (r : Rel n c x) (a : ended c k) :
    First (issued x) (2*k) ∧ arrival x (2*k)=22*k+32 := by
  have m := r.visit a.1
  have h := a.2
  have v : choice x (2*k)=2 := by
    rw [choice,show 11*(2*k)=22*k by omega]
    exact m.stopped h
  exact ⟨⟨by rw [issued,v];decide,r.clock a.1⟩,by rw [arrival,v];omega⟩

theorem Rel.alarm (r : Rel n c x) (a : ended c k) :
    (∀ t<22*k+32,run x t 3=idle t) ∧
    (∀ t,reports x t ↔ t=22*k+32) ∧
    ∀ t,22*k+32≤t → ∃ i,i<34 ∧ run x (t+i) 3≠run x (t+i+11) 3 := by
  obtain ⟨p,d⟩ := r.finish a
  have h := r.warm.break_at p
  rwa [d] at h

theorem Rel.forever (r : Rel n c x) (a : ¬Halts CTS.next CTS.halted c) :
    (∀ t,run x t 3=idle t) ∧ ∀ t,¬reports x t := by
  have h (j : Nat) : before c j := fun i _ e => a ⟨i,e⟩
  have live (j : Nat) : issued x j=false := r.clock (h (j+1)) j (by omega)
  refine ⟨fun t => r.warm.running (r.clock (h (t+1))) (by omega),?_⟩
  intro t g
  obtain ⟨i,f,_⟩ := (r.warm.exact.2.2.2 t).mp g
  exact Bool.false_ne_true ((live i).symm.trans f.1)

theorem Rel.report (r : Rel n c x) :
    (∃ t,reports x t) ↔ Halts CTS.next CTS.halted c := by
  constructor
  · rintro ⟨t,e⟩
    exact Classical.byContradiction (fun a => (r.forever a).2 t e)
  rintro ⟨j,e⟩
  let p (i : Nat) := decide ((iterateSource CTS.next c i).tape=[])
  obtain ⟨k,q⟩ := earliest (p:=p) ⟨j,decide_eq_true e⟩
  have g : ended c k :=
    ⟨fun i l v => Bool.false_ne_true ((q.2 _ l).symm.trans (decide_eq_true v)),
      of_decide_eq_true (p:=(iterateSource CTS.next c k).tape=[]) q.1⟩
  exact ⟨_,((r.alarm g).2.1 _).mpr rfl⟩

def atTime (j : Nat) := 22*j+offset (decide (j%2=1))

theorem Rel.phaseAt (r : Rel n c x) (a : before c k) :
    phase (iterateSource CTS.next c k)=(phase c ^^ decide (k%2=1)) := by
  induction k generalizing c x with
  | zero => simp [iterateSource]
  | succ k ih =>
    have d : ¬CTS.halted c := a 0 (by omega)
    rw [iterateSource,ih (r.step d) (fun j e => a (j+1) (by omega)),stage c d]
    by_cases v : k%2=1
    · rw [decide_eq_true v,decide_eq_false (by omega : ¬(k+1)%2=1)]
      cases phase c <;> decide
    rw [decide_eq_false v,decide_eq_true (by omega : (k+1)%2=1)]
    cases phase c <;> decide

end Rule30.Quick.Stop.Free.Port.Cadence
