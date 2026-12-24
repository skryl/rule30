import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGatePatch

/-!
A period-28 background supporting a permanent westward transfer. Phase advances every tick and repeats after four ticks in the moving frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- One tick as seen moving west at speed one. Offset zero is
the eastern edge of a closed western half-line. -/
def drift (x : Tape) : Tape := fun i => x (i+2) ^^ (x (i+1) || x i)

def mask (p : Nat) :=
  match p%4 with
  | 0 => 0xFC9B460
  | 1 => 0xC1F9368
  | 2 => 0xD183F26
  | _ => 0x4DA307E

def band (p : Nat) : Tape := fun i => (mask p).testBit (i%28)

theorem phase (p : Nat) : band p=band (p%4) := by
  unfold band mask
  rw [Nat.mod_mod]

theorem rotation (p i j : Nat) (e : i%28=j%28) : band p i=band p j := by
  rw [band,band,e]

theorem advance (p : Nat) : drift (band p)=band (p+1) := by
  have u : ∀q : Fin 4, ∀j : Fin 28,
      drift (band q.val) j.val=band (q.val+1) j.val := by decide +kernel
  funext i
  have z := u ⟨p%4,by omega⟩ ⟨i%28,by omega⟩
  dsimp only at z
  rw [←phase p,show band (p%4+1)=band (p+1) by
    rw [phase (p%4+1),phase (p+1),show (p%4+1)%4=(p+1)%4 by omega]] at z
  rw [drift,rotation p (i+2) (i%28+2) (by omega),
    rotation p (i+1) (i%28+1) (by omega),
    rotation p i (i%28) (by omega),rotation (p+1) i (i%28) (by omega)]
  exact z

theorem clock (p : Nat) : band p 0=false ∧ band p 1=decide (2≤p%4) := by
  have h : ∀q : Fin 4,band q.val 0=false ∧
      band q.val 1=decide (2≤q.val) := by decide +kernel
  rw [phase p]
  exact h ⟨p%4,by omega⟩

theorem offset (p : Nat) : band (p+2) 1=(!band p 1) := by
  rw [(clock _).2,(clock _).2]
  by_cases h : 2≤p%4
  · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [decide_eq_false h,decide_eq_true (by omega)];rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave
