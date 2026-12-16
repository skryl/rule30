import Rule30.WatchHeadCanalMeterThirteenCycleRead

/-! Reassigning the two entries at the first return substitutes
the new pair throughout the subsequent finite tape trace. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Data Start)
open Packet

def feed (x : Row) (q : Data) := Two.path x q q

variable {x : Row} {p : Data} {t : Nat}

private theorem literal (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

private theorem progress (a : Lower x 0 (11+(t+1)))
    (d : ∃z∈fronts p (t+1), Has x 1 19 z) :
    ∃z∈fronts p (t+2),Has (Rule30.step x) 1 19 z := by
  obtain ⟨z,e,r⟩ := d
  refine ⟨Two.image (t+1) z (x 20),?_,?_⟩
  · rw [fronts,List.mem_flatMap]
    exact ⟨z,e,by cases x 20 <;> simp⟩
  have c := literal x 0
  rw [a.current] at c
  have h := (c.append (r.append (literal x _))).after (m:=19) 1 (by decide)
  intro i l
  rw [Two.image,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact h i l

theorem natural (a : Start x p) (q : Data) (l : 1≤t) :
    feed x q (t+1)=Rule30.step (feed x q t) := by
  by_cases e : t=1
  · subst t
    exact (a.two q).sameWrites
  rw [feed,Two.future _ _ _ (by omega)]
  rfl

theorem init (a : Start x p) : view x 0=(current p 0).tape :=
  shows (by decide) ⟨_,List.mem_singleton.mpr rfl,a.2⟩

theorem boot (a : Start x p) (q : Data) (u : 1≤t) (l : t<8) :
    view (feed x q t) t=(current q t).tape := by
  apply shows l
  induction t with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => exact (a.first q).2
    | succ i =>
      rw [natural a q (by omega)]
      apply progress _ (ih (by omega) (by omega))
      exact (a.before q q (by have := Two.length q;omega)).1

theorem prefixRun (a : Start x p) (l : t<8) :
    view (run x t) t=(current p t).tape := by
  cases t with
  | zero => exact init a
  | succ i =>
    rw [←a.genuine]
    exact boot a p (by omega) l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
