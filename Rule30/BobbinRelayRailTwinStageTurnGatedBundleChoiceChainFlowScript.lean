import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowStep

/-! The rear schedule is compiled into the initial records. This definition only expands the finite prefix needed for each particular cell. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

abbrev Program := Nat → Nat

def next (u : Program) : Program := fun k => u (k+1)

def film (u : Program) (j z : Nat) : Bool :=
  if z<size (u 0) then block (u 0) (j != 0) z
  else film (next u) (reload (u 0) j) (z-size (u 0))
termination_by z
decreasing_by
  have g : 0<size (u 0) := by unfold size span;omega
  omega

theorem splitFilm (u : Program) (j : Nat) :
    film u j=emit (u 0) (j != 0) (film (next u) (reload (u 0) j)) := by
  funext z
  rw [film,emit,Rec.concat]

theorem locks (u : Program) (j : Nat) : steadyTail (film u j) := by
  intro q
  induction q generalizing u j with
  | zero =>
    rw [splitFilm]
    exact ⟨size (u 0)+0,by unfold size span;omega,(blockLock _ _).concat (Orbit.zero _)⟩
  | succ q ih =>
    obtain ⟨l,h,t⟩ := ih (next u) (reload (u 0) j)
    rw [splitFilm]
    exact ⟨size (u 0)+l,by unfold size span;omega,(blockLock _ _).concat t⟩

def ready (f : Tape → Tape) (n B j : Nat) (u : Program) :=
  page f n B (u 0) (film u j)

variable {f : Tape → Tape} {n B i j : Nat}

theorem execute (p : Supports f n B i j) (u : Program) :
    let d := u 0
    steps (ready f n B j u) (15*rate d)=
      ready (Table.put d n f) (n+size d) (B+gain d) (reload d j) (next u) := by
  dsimp only [ready]
  rw [splitFilm u j]
  exact advance p (u 0) _ (locks _ _)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
