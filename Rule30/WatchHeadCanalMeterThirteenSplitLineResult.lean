import Rule30.WatchHeadCanalMeterThirteenSplitLineRoute

/-! The first generated slot can shift the first report at every
distance by one lap. Suppressing the second slot vetoes the report.
The actual two positive computations run without either edit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
open Two (Data)
open Link (bearing near distance)
open Cycle (date Miss alarm)

variable {x z : Row} {n : Nat} {p : Data} {a u : Bool}

theorem Start.veto (h : Start x n p) (a : Bool) : Link.Quiet (path x n (a,false)) := by
  let y := path x n (a,false)
  have low (i : Nat) : Lower (y i) 41 (10+i) :=
    lower41 (moveLow ((h.localRow.waiting a).1 i).1)
  have sane (i : Nat) : Lower (y i) 0 (11+i) ∧ ¬hit (y i) 0 :=
    ⟨(low i).west.phase (by omega),(low i).behind⟩
  exact ⟨fun j => Link.live (fun i _ => sane i) (Link.rest (low _)),fun j => Link.rest (low _),
    fun _ => Cycle.dormant (fun i _ => (sane i).1 3)⟩

theorem Start.miss (h : Start x n (a,true)) (v : permitted a u) :
    Miss (path x n (u,true)) (arrival n u) := by
  rw [show arrival n u=date (lap n u)+13 by
    unfold date lap Link.lap arrival bell;cases u <;> simp <;> omega]
  exact (h.report v).2.2.2.2

theorem ordinary (a : Bool) : permitted a a := by cases a <;> simp [permitted]

theorem Start.positive (h : Start x n (a,true)) :
    Link.Report (run x) (lap n a) ∧ Miss (run x) (arrival n a) := by
  rw [←h.real]
  exact ⟨h.report (ordinary _),h.miss (ordinary _)⟩

theorem Start.negative (h : Start x n (a,false)) : Link.Quiet (run x) := by
  rw [←h.real]
  exact h.veto _

theorem Start.result (h : Start x n p) :
    Aligned (run (near x (bearing n))) p ∧
    ((∃t,Cycle.alarm (run x) t) ↔ halt p) ∧
    (halt p → Miss (run (near x (bearing n))) (bell p.1) ∧
      Miss (run x) (arrival n p.1)) ∧
    (¬halt p → Link.Quiet (run x)) := by
  refine ⟨h.localRow.agree,?_⟩
  rw [outcome]
  rcases p with ⟨a,b⟩
  cases b
  · exact ⟨iff_of_false (fun ⟨i,v⟩ => h.negative.2.2 i v) Bool.false_ne_true,
      fun f => False.elim (Bool.false_ne_true f),fun _ => h.negative⟩
  have r := h.positive.2
  have t := h.localRow.sent a
  dsimp only at t
  rw [h.localRow.genuine] at t
  exact ⟨iff_of_true ⟨_,r.2.2.2.1⟩ rfl,fun _ => ⟨t.2,r⟩,fun f => False.elim (f rfl)⟩

theorem delayed (h : Start x n (false,true)) (g : Start z n (true,true)) :
    let y := path x n (true,true)
    (∀i<4,y i=run x i) ∧ y 4=trial (run x 4) (bearing n+8) false ∧
    (∀i,y (4+i)=run (y 4) i) ∧
    Miss y (arrival n true) ∧ arrival n true=arrival n false+13 ∧
    ∀i≤arrival n true,y i (-3)=run z i (-3) := by
  have b := h.miss (u:=true) (Or.inl rfl)
  have c := g.positive.2
  refine ⟨fun _ l => same _ _ _ l,h.delay,tail _ _ _ (by decide),b,?_,?_⟩
  · unfold arrival bell;simp;omega
  intro i l
  rcases Nat.lt_or_eq_of_le l with e|e
  · exact (b.1 i e).trans (c.1 i e).symm
  subst i
  exact b.2.1.trans c.2.1.symm

theorem result (n : Nat) (p : Data) :
    let x := source n p
    Aligned (run (near x (bearing n))) p ∧ ((∃t,Cycle.alarm (run x) t) ↔ halt p) ∧
    (halt p → Miss (run (near x (bearing n))) (bell p.1) ∧
      Miss (run x) (arrival n p.1)) ∧
    (¬halt p → Link.Quiet (run x)) :=
  (mounted n p).result

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split.Line
