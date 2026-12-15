import Rule30.CompassGrowthCounterRacePairTagNandMachine

/-!
Every command consumes the actual head and advances by its
ordinary cyclic tag rule. The only initial latency is nine ticks.
Every tick of a nonterminal transition is dark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Stop (detector)

variable {n i t r d : Nat} {x y : Bool} {z : Row} {c : Config}

theorem after_first (a : Queue.Flare.first z t) (l : r≤t) :
    Queue.Flare.first (run z r) (t-r) := by
  refine ⟨?_,?_⟩
  · rw [←run_add,Nat.add_sub_of_le l];exact a.1
  intro j h
  rw [←run_add];exact a.2 _ (by omega)

theorem later (a : Queue.Flare.first z t) (l : r≤t) :
    detector.eventually (run z r) :=
  ⟨t-r,(Stop.fires _).mpr (after_first a l).1⟩

theorem wait_first (a : Queue.Flare.first z t) (l : d≤t) : Quiet z d :=
  fun _ h e => a.2 _ (by omega) ((Stop.fires _).mp e)

theorem prior (h : i<loops n) (x y : Bool) (l : r+d≤11) :
    Quiet (run (field n x y) (stamp i+r)) d := by
  intro j a
  rw [←run_add,Stop.fires]
  exact clear (by unfold tick start stamp;omega)

theorem Gate.delay (g : Gate z false) : Queue.Flare.first z 28 := by
  obtain ⟨n,rfl⟩ := g.cold rfl
  exact (singleton n).2.2.2.2.2.2.2

theorem Gate.wait (g : Gate z y) (x : Bool) : Quiet (pointIn z x) 11 := by
  cases x
  · exact wait_first g.stop (by decide)
  rw [g.same]
  cases y
  · exact wait_first g.delay (by decide)
  exact fun i _ e => (g.live rfl).safe ⟨i,e⟩

theorem Gate.during (g : Gate z y) (x : Bool) (l : r+d≤11) :
    Quiet (run (pointIn z x) r) d := by
  intro j h
  rw [←run_add];exact g.wait x _ (by omega)

theorem At.finish (a : At c z) (h : CTS.halted c) : detector.eventually z := by
  cases a with
  | @generated z y g x =>
    cases x <;> cases y
    · exact later g.stop (by decide)
    all_goals exact False.elim (List.cons_ne_nil _ _ h)
  | empty e => exact e
  | _ => contradiction

theorem At.advance (a : At c z) (h : ¬CTS.halted c) :
    At (CTS.next c) (run z (duration c)) ∧ Quiet z (duration c) := by
  cases a with
  | pre0 n x y i l =>
    change At _ (run (run _ _) 1) ∧ Quiet _ 1
    rw [←run_add]
    exact ⟨.pre1 n x y i l,prior (r:=0) l x y (by decide)⟩
  | pre1 n x y i l =>
    change At _ (run (run _ _) 1) ∧ Quiet _ 1
    rw [←run_add]
    exact ⟨.pre2 n x y i l,prior l x y (by decide)⟩
  | pre2 n x y i l =>
    change At _ (run (run _ _) 9) ∧ Quiet _ 9
    have p (w : Tape) : CTS.next (cfg 2 (true::w))=cfg 0 w := by
      simp [CTS.next,cfg,program]
    rw [p,←run_add,show stamp i+2+9=stamp (i+1) by unfold stamp;omega]
    exact ⟨handoff l x y,prior l x y (by decide)⟩
  | pair g x =>
    refine ⟨?_,g.during (r:=0) (d:=1) x (by decide)⟩
    cases x
    · exact .older g false
    exact .older g true
  | @older z y g x =>
    refine ⟨?_,g.during (r:=1) (d:=1) x (by decide)⟩
    cases x
    · cases y <;> exact .generated g false
    cases y <;> exact .generated g true
  | @generated z y g x =>
    refine ⟨?_,g.during (r:=2) (d:=9) x (by decide)⟩
    change At _ (run (run _ _) 9)
    rw [←run_add]
    cases x <;> cases y
    · exact False.elim (h rfl)
    · exact .one (last (g.live rfl)) (after_first g.stop (by decide))
    · rw [g.same]
      exact .empty (later g.delay (by decide))
    rw [g.same]
    have m : Gate (run z 11) true := gate_of ((g.live rfl).again 1)
    have e := At.pair m true
    rwa [m.same] at e
  | one g f => exact ⟨.zero g.read.2 (after_first f (r:=1) (by decide)),wait_first f (by decide)⟩
  | zero _ f => exact ⟨.empty (later f (by decide)),wait_first f (by decide)⟩
  | empty _ => exact False.elim (h rfl)

def sim : Simulation (@CTS.next program) CTS.halted detector where
  Rel c z := ∃d,d≤9 ∧ At c (run z d) ∧ Quiet z d
  finish := by
    rintro c z ⟨d,_,r,_⟩ h
    obtain ⟨i,e⟩ := r.finish h
    exact ⟨d+i,by rwa [run_add]⟩
  advance := by
    rintro c z ⟨d,_,r,a⟩ h
    obtain ⟨g,q⟩ := r.advance h
    have e : 0<duration c := by unfold duration;split <;> decide
    refine ⟨d+duration c,by omega,⟨0,by decide,?_,fun _ s => False.elim (by omega)⟩,?_⟩
    · rw [run_add,run];exact g
    intro j l
    by_cases p : j<d
    · exact a _ p
    rw [show j=d+(j-d) by omega,run_add]
    exact q _ (by omega)

theorem installed (n : Nat) (x y : Bool) :
    sim.Rel (CTS.initial program (input n x y)) (field n x y) := by
  refine ⟨9,by decide,begin_at n x y,?_⟩
  intro i h
  rw [Stop.fires]
  exact clear (by unfold tick start stamp;omega)

theorem correct (n : Nat) (x y : Bool) :
    Halts CTS.next CTS.halted (CTS.initial program (input n x y)) ↔ detector.eventually (field n x y) :=
  sim.correct (installed n x y)

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
