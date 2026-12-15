import Rule30.QuickStopFlagsLive

/-! The first generated mark, first spatial report, first missed
high and loss of period eleven are all on the same ordinary run. -/
namespace Rule30.Quick.Stop.Flags
open Rotor.Front.Pair.Compass.Queue.Flare
open Grove (input target program stepAt base)

variable {d i : Nat} {w : Tape}

def Leading (w : Tape) (i : Nat) := w[i]?=some true ∧ ∀ j<i,w[j]?≠some true

theorem first_pulse (f : Leading w i) (d : Nat) : First (line d w) (trial d i) := by
  refine ⟨(selected _ _ _).mpr ⟨i,f.1,rfl⟩,?_⟩
  intro k l
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,v,rfl⟩ := (selected _ _ _).mp h
  exact f.2 _ (by unfold trial at l;omega) v

theorem first_mark (h : w.length=2^d) (f : Leading w i) :
    Grove.First (input d w) (stepAt (base d+i)) := by
  refine ⟨?_,(classified h _).mpr ⟨i,f.1,rfl⟩⟩
  intro j l
  refine ⟨productive h j,?_⟩
  intro u
  obtain ⟨a,g,rfl⟩ := (classified h j).mp u
  exact f.2 _ (by unfold stepAt at l;omega) g

theorem breakdown (f : Leading w i) (d : Nat) :
    let x := start d w
    let t := 22*(base d+i)+17
    (alarm.fires (run x (t-2)) ∧ ∀ j<t-2,¬alarm.fires (run x j)) ∧
    (∀ j<t,run x j 3=idle j) ∧ loss x t ∧ mark x t ∧
    (∀ j<t,¬mark x j) ∧
    ∀ u,t≤u → ∃ a,a<43 ∧ run x (u+a) 3≠run x (u+a+11) 3 := by
  have y := first_pulse f d
  have g := active d w
  dsimp only
  rw [show 22*(base d+i)+17=11*trial d i+6 by unfold trial;omega,
    show 11*trial d i+6-2=11*trial d i+4 by omega]
  exact ⟨g.first y,fun _ l => g.through y l,(g.detect y (by unfold trial;omega)).1,
    (g.word y).1,(g.word y).2,fun _ l => g.irreversible (spaced _) y.1 l⟩

theorem forever (d : Nat) (off : ∀ j : Nat,w[j]?≠some true) (t : Nat) :
    run (start d w) t 3=idle t ∧ ¬alarm.fires (run (start d w) t) := by
  have q (j : Nat) : line d w j=false := by
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨i,a,_⟩ := (selected _ _ _).mp g
    exact off _ a
  have a := active d w
  refine ⟨a.quiet (fun j _ => q j),?_⟩
  intro f
  obtain ⟨k,u,_⟩ := (a.exact t).mp f
  exact Bool.false_ne_true ((q k).symm.trans u)

theorem all_zero (d t : Nat) :
    run (start d (Grove.dark d)) t 3=idle t ∧
      ¬alarm.fires (run (start d (Grove.dark d)) t) :=
  forever d (by
    intro j
    by_cases a : j<2^d
    · simp [Grove.dark,List.getElem?_eq_getElem,a]
    simp [Grove.dark,List.getElem?_eq_none (by simp;omega :
      (List.replicate (2^d) false).length≤j)]) t

theorem placed (d : Nat) (w : Tape) :
    (build d w).width=5+286*(base d+w.length) ∧
    (build d w).stop=35+3*2^d := by
  simp [build,Plan.width,Plan.stop]

end Rule30.Quick.Stop.Flags
