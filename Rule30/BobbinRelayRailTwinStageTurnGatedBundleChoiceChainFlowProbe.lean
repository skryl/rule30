import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowScript

/-! At any entrance the raw front is a unary word. The next count and the current rear sign can be read at another ray 780 ticks later. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {n i j B : Nat} {f : Tape → Tape}

theorem localRead (p : Supports f n B i j) (u : Program) :
    let x := ready f n B j u
    (∀z≤i, steps x (15*z) (n-1)=(z != i)) ∧
    (∀z≤credit i j,steps x (780+15*z) (n+1119)=(z != credit i j)) ∧
    steps x (780+15*credit i j+5) (n+1118)=(j != 0) := by
  let s := seed (u 0+1)
  have h := p s
  have l := h.size
  have w : 1120≤size (u 0) := by unfold size span;omega
  have bi := h.toInput.creditRead
  dsimp only [ready]
  rw [splitFilm u j]
  have a := headAt p (u 0) (film (next u) (reload (u 0) j))
  refine ⟨?_,?_,?_⟩
  · intro z v
    rw [through a _ _ (by omega),head,←steps_add,
        show 28+15*B+15*z=28+15*(B+z) by omega,steps_add]
    have q := forward_sample (n:=n-1) (r:=B+z) (a:=B+i) (x:=steps (f s) 28)
      (by rw [show n-1+1=n by omega];exact h.ends.front) (by omega)
    rw [run_eq] at q
    rw [q]
    by_cases t : z=i
    · simp [t]
    rw [bne_iff_ne.mpr t]
    exact bne_iff_ne.mpr (by omega)
  · intro z v
    rw [through a _ _ (by omega),head,←steps_add,show 28+15*B+(780+15*z)=808+15*B+15*z by omega]
    exact bi.1 z v
  rw [through a _ _ (by omega),head,←steps_add,
    show 28+15*B+(780+15*credit i j+5)=808+15*B+15*credit i j+5 by omega]
  exact bi.2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
