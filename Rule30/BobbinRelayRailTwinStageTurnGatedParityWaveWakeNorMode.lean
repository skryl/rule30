import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorTruth

/-!
The local mode is computable from one settled period of offsets two and three.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A finite test suffices to choose the gate offset and input polarity. -/
def overlap (a b : Tape) (t p : Nat) :=
  (List.range (2*p)).any (fun i => a (t+i) && b (t+i))

def mode (x : Row) (o d : Int) (T p : Nat) :=
  !(overlap (lane x o (d+2)) (lane x o (d+3)) (start T p) p)

variable {a b : Tape} {T p : Nat}

theorem test (h : Anti a T p) (g : Reset a b T) (v : 0<p) :
    overlap a b (T+p+1) p=true ↔ ¬Dry a b (T+p+1) := by
  simp only [overlap,List.any_eq_true,List.mem_range,Bool.and_eq_true]
  constructor
  · rintro ⟨i,_,A,B⟩ w
    exact w (T+p+1+i) (by omega) ⟨A,B⟩
  intro w
  apply Classical.byContradiction
  intro e
  apply w
  intro t u l
  have f : Cycle a (T+p+1) (2*p) := fun _ k => repeats h _ (by omega)
  obtain ⟨r,y,z,A,B⟩ := bound f (settled h g) (by omega) (Nat.le_refl _) u l.1 l.2
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le y
  exact e ⟨i,by omega,A,B⟩

theorem complete {x : Row} {o d : Int} (h : Toggle x o d T (4*p)) (v : 0<4*p) :
    Recurrent x o d T (4*p) (mode x o d T (4*p)) := by
  have w := test (mirror h) (reset h) v
  unfold mode start
  cases e : overlap (lane x o (d+2)) (lane x o (d+3)) (prime T (4*p)+4*p+1) (4*p) with
  | false =>
    apply fallback h
    apply Classical.byContradiction
    intro u
    rw [w.mpr u] at e
    contradiction
  | true =>
    have r := w.mp e
    apply direct h
    have a := mirror h
    have b := reset h
    unfold start
    rw [show 4*p=2*(2*p) by omega] at a b r ⊢
    exact live a b r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
