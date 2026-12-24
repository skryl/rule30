import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveMemory

/-!
Different simultaneous values in one lane force different observations across any pair of consecutive lanes arbitrarily far to the east.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o : Int} {t k : Nat}

/-- Consecutive lanes determine their western neighbor. -/
theorem recover {d : Int}
    (a : rail x o t (d+1)=rail y o t (d+1))
    (b : rail x o t (d+2)=rail y o t (d+2))
    (c : rail x o (t+1) (d+2)=rail y o (t+1) (d+2)) :
    rail x o t d=rail y o t d := by
  rw [tick,tick,a,b] at c
  exact Bool.xor_left_inj.mp c

def Span (x y : Row) (o : Int) (t : Nat) (d : Int) (k : Nat) :=
  ∀s≤k,rail x o (t+s) d=rail y o (t+s) d ∧
    rail x o (t+s) (d+1)=rail y o (t+s) (d+1)

theorem inferLeft (d : Int) (h : Span x y o t (d+↑k) k) : rail x o t d=rail y o t d := by
  induction k with
  | zero =>
    have a := (h 0 (by omega)).1
    rwa [show d+↑(0 : Nat)=d by omega] at a
  | succ k ih =>
    apply ih
    rw [show d+↑(k+1 : Nat)=d+↑k+1 by omega] at h
    intro s l
    have a := h s (by omega)
    have b := h (s+1) (by omega)
    rw [show d+↑k+1+1=d+↑k+2 by omega] at a b
    rw [←Nat.add_assoc] at b
    exact ⟨recover a.1 a.2 b.2,a.1⟩

theorem distributed {d : Int} (h : rail x o t d≠rail y o t d) (k : Nat) :
    ∃s≤k,rail x o (t+s) (d+↑k)≠rail y o (t+s) (d+↑k) ∨
       rail x o (t+s) (d+↑k+1)≠rail y o (t+s) (d+↑k+1) := by
  apply Classical.byContradiction
  intro e
  apply h
  apply inferLeft (k:=k)
  intro s l
  constructor
  · exact Classical.byContradiction (fun h => e ⟨s,l,Or.inl h⟩)
  exact Classical.byContradiction (fun h => e ⟨s,l,Or.inr h⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
