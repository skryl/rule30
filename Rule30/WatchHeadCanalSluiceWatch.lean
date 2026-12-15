import Rule30.WatchHeadCanalSluiceInstall

/-! For every admissible entry time, any symbols on and above the
port, and arbitrary replacements behind the moving frontier during
the transit, exactly one cell controls all detector outcomes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open ForwardLoom.Balance (keepBelow)
open ForwardLoom.Scale (detector)

variable (m t : Nat) {x : Row} {y : Nat → Row}

theorem exclusive (a : t≤(station m).ticks)
    (h : Fresh m (y 0) t) (f : Front y (port m t) ((station m).ticks-t)) :
    let d := (station m).ticks-t
    (∀u≤d,¬detector.fires (y u)) ∧
    ∀u,detector.fires (run (y d) u) ↔ u=residual m ∧ y 0 (port m t)=true := by
  have g := relay m t a h f
  refine ⟨g.1,?_⟩
  intro u
  rw [release m (keepBelow (armed m) g.2.1),g.2.2]

theorem after (a : t≤(station m).ticks) (h : Fresh m x t) (u : Nat) :
    detector.fires (run x u) ↔ t+u=report m ∧ x (port m t)=true := by
  have g := exclusive m t (y:=run x) a h (ordinary _ _ _)
  have b : 0<residual m := by unfold residual;omega
  by_cases l : u≤(station m).ticks-t
  · exact iff_of_false (g.1 u l) (by unfold report;omega)
  let d := (station m).ticks-t
  have r := g.2 (u-d)
  rw [←run_add,show (station m).ticks-t+(u-d)=u by unfold d;omega] at r
  rw [r,report]
  exact and_congr_left fun _ => by unfold d;omega

theorem controlled (a : t≤(station m).ticks) (h : Fresh m x t) :
    detector.eventually x ↔ x (port m t)=true := by
  constructor
  · rintro ⟨u,f⟩
    exact ((after m t a h u).mp f).2
  intro g
  refine ⟨report m-t,(after m t a h _).mpr ⟨?_,g⟩⟩
  unfold report
  omega

theorem exact (a : t≤(station m).ticks) (h : Fresh m (run x t) t) (u : Nat) :
    detector.fires (run x u) ↔ u=report m ∧ run x t (port m t)=true := by
  by_cases l : u<t
  · exact iff_of_false (before m t (y:=x) a h (by omega : u≤_)) (by unfold report;omega)
  have z := after m t a h (u-t)
  rwa [←run_add,Nat.add_sub_of_le (by omega : t≤u)] at z

theorem programmed (a : t≤(station m).ticks) (b : 0<t) (x : Row) (u : Nat) :
    detector.fires (run (attach m t x) u) ↔ u=report m ∧ run x t (port m t)=true := by
  have z := attached m t x b
  rw [exact m t (x:=attach m t x) a z.1,z.2 t (by omega) _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
