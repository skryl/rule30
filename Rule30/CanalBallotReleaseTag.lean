import Rule30.CanalBallotReleaseClock

/-! On the unmodified orbit, first empty is equivalent to a break
of the stationary heartbeat. Either diagnostic is a literal change
of a single evolved cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
open Pending (Seed path admissible)
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

variable {x : Row} {b : Int} {p q c u v : Bool} {k m : Nat}

theorem exhausted (h : Seed x b p q c) (a : admissible u v=true)
    (r : Pending.active p q c u v=true) :
    FirstAt (fun k => read (path x (b-41) u v) b k=[]) 20 := by
  constructor
  · dsimp only
    rw [display h a _ (.inl (by decide))]
    exact (done r).1
  intro k l
  dsimp only
  rw [display h a _ (.inl (by omega))]
  exact (done r).2 k l

theorem forever (h : Seed x b p q c) (a : admissible u v=true)
    (r : Pending.active p q c u v=false) (k : Nat) :
    read (path x (b-41) u v) b k≠[] := by
  rw [display h a _ (.inr r)]
  exact endless r k

theorem raw (h : Seed x b p q c) (u v : Bool) :
    path x (b-41) u v 64 (b-14)=(!Pending.active p q c u v) := by
  change Gate.switch (Pending.decision x (b-41) u) (b-41+27) v (b-14)=_
  rw [Gate.switch,decide_eq_true (by omega),Bool.true_and,(h.cause u).2.2]
  unfold Pending.active
  cases v <;> simp

theorem trigger (h : Seed x b p q c) (a : admissible u v=true) :
    FirstAt (fun k => read (path x (b-41) u v) b k=[]) 20 ↔
    path x (b-41) u v 64 (b-14)=false := by
  rw [raw h]
  cases r : Pending.active p q c u v with
  | true => exact iff_of_true (exhausted h a r) rfl
  | false => exact iff_of_false (fun z => forever h a r _ z.1) (by decide)

theorem alarm (h : Seed x (post m) p q c) (a : 0<m)
    (g : admissible u v=true) :
    let y := path x (post m-41) u v
    ((∃t,Cycle.alarm y t) ↔ y 64 (post m-14)=false) ∧
    (y 64 (post m-14)=false → Cycle.Miss y (1677*m+Pending.late p q v+8)) := by
  dsimp only
  rw [raw h,Bool.not_eq_false']
  refine ⟨?_,h.detect a g⟩
  cases r : Pending.active p q c u v with
  | true => exact iff_of_true ⟨_,(h.detect a g r).2.2.2.1⟩ rfl
  | false => exact iff_of_false (fun ⟨t,z⟩ => h.silent a g r t z) (by decide)

theorem machine (h : Seed x (post m) p q c) (a : 0<m) :
    (∀k, Covers p q c false false k →
      read (run x) (post m) k=(current p q c k).tape) ∧
    ((∃t,Cycle.alarm (run x) t) ↔ halt p q c) ∧
    (halt p q c → Cycle.Miss (run x) (1677*m+8)) ∧
    (halt p q c → FirstAt (fun k => read (run x) (post m) k=[]) 20) ∧
    (¬halt p q c → ∀k,read (run x) (post m) k≠[]) := by
  have z := alarm h a (u:=false) (v:=false) (by decide)
  dsimp only at z
  rw [raw h,Bool.not_eq_false',Pending.genuine] at z
  have eq : halt p q c ↔ Pending.active p q c false false=true := by
    rw [outcome]
    cases p <;> cases q <;> cases c <;> rfl
  rw [eq]
  refine ⟨fun k d => ?_,z.1,z.2,fun r => ?_,fun r => ?_⟩
  · have j := display h (by decide) k d
    rw [ordinary,Pending.genuine] at j
    exact j
  · rw [←Pending.genuine x (post m-41)]
    exact exhausted h (by decide) r
  rw [←Pending.genuine x (post m-41)]
  exact forever h (by decide) (by simpa using r)

theorem switch (h : Seed x (post m) p q c) (a : 0<m) :
    let y := Repair.intervene x 64 (post m-14)
    ((∃t,Cycle.alarm y t) ↔ ¬halt p q c) ∧
    (¬halt p q c → Cycle.Miss y (1677*m+Pending.late p q true+8)) := by
  have z := alarm h a (u:=false) (v:=true) (by decide)
  dsimp only at z
  rw [raw h,Bool.not_eq_false',Pending.decisionChange] at z
  have eq : (¬halt p q c) ↔ Pending.active p q c false true=true := by
    rw [outcome]
    cases p <;> cases q <;> cases c <;> decide +kernel
  rw [eq]
  exact z

theorem headTest (h : Seed x (post m) p q c) (a : 0<m) :
    let y := Repair.intervene x 53 (post m-22)
    ((∃t,Cycle.alarm y t) ↔ (p && q)=true) ∧
    (∀ k,Covers p q c true false k → read y (post m) k=(expected p q c true false k).tape) := by
  have z := alarm h a (u:=true) (v:=false) (by decide)
  dsimp only at z
  rw [raw h,Bool.not_eq_false',Pending.headChange] at z
  have eq : Pending.active p q c true false=(p && q) := by
    cases p <;> cases q <;> cases c <;> rfl
  rw [eq] at z
  refine ⟨z.1,fun k d => ?_⟩
  rw [←Pending.headChange]
  exact display h (by decide) k d

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Release
