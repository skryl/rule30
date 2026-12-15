import Rule30.HiddenTileTwigPlace

/-! The terminal read occupies the same lattice site as one
further ordinary read. Either occupied edit, including on
that final step itself, is visible at the stationary terminal. -/
namespace Rule30.HiddenTile.Twig
open Fir (view)
open Willow (Slot Test older)

variable {x : Row} {f : Feed} {N k d j : Nat} {i : Slot} {p : Test}

theorem atEnd (x : Row) (N : Nat) : terminal x N=launch x N N := by
  rw [terminal,actual,sameTime,atLaunch,window]

theorem finalTime (x : Row) (N : Nat) :
    dock (orbit x N)=run (centered x N) (23509*N+7335) := by
  funext k
  rw [dock,orbit,Fir.view_run,←run_add,centered,Fir.view_run,duration,shift,loss,
      view,view,view]
  congr 1;omega

theorem terminalEdit (x : Row) (N d j : Nat) :
    adjusted x N N d j (finish N)=
      Oak.edit (dock (orbit x N)) 0 d (j+41) (Elm.finish 0) := by
  rw [finalTime,adjusted,show tick N d=23509*N+7335+(8642+d) by unfold tick;omega,
    show finish N=23509*N+7335+Elm.finish 0 by unfold finish Elm.finish;omega,
    Alder.resume,Oak.edit,Nat.mul_zero,Nat.zero_add]
  rw [show site N j+↑(loss N)= -8696+↑(j+41:Nat) by unfold site loss;omega]

theorem Loaded.canceled (g : Loaded x f N i p) (a : Cedar.occupied (finalRow x N)) (s : Strike d j) :
    Elm.Station (adjusted x N N d j) (finish N) false := by
  have z : Oak.Strike d (j+41) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Oak.Strike <;> decide
  have l : Oak.marked (dock (orbit x N)) 0 := a
  have v := g.last.ready.1.vetoLast l z
  apply g.output.modified
  · change Elm.Output (adjusted x N N d j) _ _
    rw [Elm.Output,terminalEdit]
    exact v
  · unfold tick finish
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  unfold loss site
  omega

theorem terminalVeto (a : Cedar.occupied (launch (board f N i p) N N)) (s : Strike d j) :
    Recorded (editBoard (board f N i p) N N d j) N false := by
  rw [←atEnd,terminal,actual,original] at a
  rw [editedBoard]
  exact record ((placed f N i p).canceled a s)

theorem uniform (h : k≤N) (f : Feed) (i : Slot) :
    Raw (launch (board f N i older) N k) (older (state f 0 i k)) := by
  rcases Nat.lt_or_eq_of_le h with l|rfl
  · exact writer l f i older
  rw [←atEnd]
  exact lastRaw f _ i older

theorem measuredAt (f : Feed) (N : Nat) (i : Slot) (p : Test) :
    let x := board f N i p
    (Elm.alarm (run x) ↔ Cedar.occupied (launch x N N)) ∧
    (Elm.detector.eventually x ↔ Cedar.occupied (launch x N N)) := by
  dsimp only
  rw [←atEnd]
  exact resultAt f N i p

end Rule30.HiddenTile.Twig
