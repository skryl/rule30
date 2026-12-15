import Rule30.QuickIslandsCode
import Rule30.Front

/-! A functional full-row simulation at all command boundaries,
also past a first mark. The physical observer uses only sites
one through five. -/
namespace Rule30.Quick.Islands.Tag

def Layout.view (d : Layout) (w : Tape) (j : Nat) := run (d.install w) (d.clock w j)

theorem Layout.immediate (d : Layout) (w : Tape) (j : Nat) :
    watch.fires (d.view w j) ↔ target.marked (config w j) := by
  rw [Layout.view,d.exact]
  constructor
  · rintro ⟨i,h,e⟩
    rwa [d.same _ _ _ e]
  exact fun h => ⟨j,h,rfl⟩

def Layout.sim (d : Layout) : Simulation (@CTS.next machine) target.marked watch where
  Rel s x := ∃ w j,s=config w j ∧ x=d.view w j
  finish := by
    rintro _ _ ⟨w,j,rfl,rfl⟩ m
    exact ⟨0,(d.immediate _ _).mpr m⟩
  advance := by
    rintro _ _ ⟨w,j,rfl,rfl⟩ m
    have a := d.forward w j (j+1) (by omega)
    refine ⟨d.clock w (j+1)-d.clock w j,by omega,⟨w,j+1,(more w j).symm,?_⟩,?_⟩
    · rw [Layout.view,Layout.view,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l h
    rw [Layout.view,←run_add,d.exact] at h
    obtain ⟨i,f,e⟩ := h
    rcases Nat.lt_trichotomy i j with u|u|u
    · have := d.forward w i j u;omega
    · exact m (u ▸ f)
    by_cases b : i=j+1
    · rw [b] at e;omega
    have := d.forward w (j+1) i (by omega)
    omega

theorem Layout.initial (d : Layout) (w : Tape) :
    d.sim.Rel (CTS.initial machine w) (d.code.row w) := by
  rw [d.encoding]
  exact ⟨w,0,rfl,rfl⟩

theorem Layout.certificate (d : Layout) (w : Tape) :
    watch.eventually (d.code.row w) ↔ Halts CTS.next target.marked (CTS.initial machine w) :=
  (d.sim.correct (d.initial w)).symm

private def zero : Row := fun _ => false

private theorem tip (d : Layout) (w : Tape) : Rightmost (d.install w) zero 10 := by
  constructor
  · have a := d.east w 9
    change d.install w 10=true at a
    rw [a];decide
  intro i hi
  obtain ⟨j,rfl,h⟩ : ∃ j : Nat,i=1+↑j ∧ 10≤j := ⟨(i-1).toNat,by omega,by omega⟩
  rw [d.east]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a8<2^10)
    (Nat.pow_le_pow_right (by decide) h))

private theorem end_at (d : Layout) (w : Tape) (t : Nat) :
    Rightmost (run (d.install w) t) zero (10+↑t) := by
  have a : run zero t=zero := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  have b := (tip d w).after t
  rwa [a] at b

theorem Layout.distinct (d : Layout) (w v : Tape) (m n : Nat)
    (h : run (d.install w) m=run (d.install v) n) : w=v ∧ m=n := by
  have a := end_at d w m
  rw [h] at a
  have := a.unique (end_at d v n)
  have g : m=n := by omega
  subst n
  refine ⟨d.unique w ?_,rfl⟩
  by_cases p : w=v
  · rw [p]
  exfalso
  have diff : d.install w≠d.install v := fun e => p (d.unique w e)
  exact run_ne_of_bounded (r:=10) diff
    (fun i l => ((tip d w).2 i l).trans ((tip d v).2 i l).symm) m h

theorem Layout.functional (d : Layout) {x : Row} {s r : CTS.Config machine}
    (a : d.sim.Rel s x) (b : d.sim.Rel r x) : s=r := by
  obtain ⟨w,i,rfl,e⟩ := a
  obtain ⟨v,j,rfl,q⟩ := b
  obtain ⟨rfl,h⟩ := d.distinct _ _ _ _ (e.symm.trans q)
  rw [d.same _ _ _ h]

end Rule30.Quick.Islands.Tag
