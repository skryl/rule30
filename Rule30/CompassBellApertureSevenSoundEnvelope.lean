import Rule30.CompassBellApertureSevenSoundBatch

/-! A marked appendant with sufficient length gives the packet
time to reach an unbounded number of stationary oscillators before
the actual marked Queue command completes. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Envelope
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming launch → ignite
open Flare.Focus.Path renaming state → sourceAt
open Flare.Focus.Path (elapsed)
open SparseTag (Bits)

def stamp (period : Nat) (p : CTS.Program) (w : Bits) (i : Nat) := period*elapsed p w i

theorem growth {j : Nat} (tail extra : Bits) (h : 4096≤body extra) :
    ignite j (true::tail)+2^(limit j (true::tail))*4096≤ignite (j+3) (tail++extra) := by
  have g := Nat.mul_le_mul_left (2^(limit (j+3) tail)) h
  rw [added,←pop j true,consLimit]
  omega

variable {p : CTS.Program} {w : Bits} {i P : Nat}

theorem inside (h : 0<P) (live : Flare.Focus.Path.live p w i) (head : (sourceAt p w i).tape.head?=some true)
    (a : 4096≤body (p.rules (sourceAt p w i).phase)) {j : Nat} (l : j≤stamp P p w i) :
    stamp P p w i < Shell.date (stamp P p w i) j ∧
      Shell.date (stamp P p w i) j < stamp P p w (i+1) := by
  have step : ∃ z,(sourceAt p w i).tape=true::z ∧
      (sourceAt p w (i+1)).tape=z++p.rules (sourceAt p w i).phase := by
    rw [Flare.Focus.Path.successor]
    cases e : sourceAt p w i with
    | mk q tape =>
      rw [e] at head
      cases tape with
      | nil => contradiction
      | cons b z =>
        have g : b=true := Option.some.inj head
        subst b
        exact ⟨_,rfl,rfl⟩
  obtain ⟨z,k,r⟩ := step
  have f := growth (j:=3*i) z _ a
  have b := (Rotor.Front.Pair.Compass.Queue.range (3*i) (true::z)).2
  have u := Nat.two_pow_pos (limit (3*i) (true::z))
  have c := Nat.mul_le_mul_left P b
  have d := Nat.mul_le_mul_left P f
  rw [Nat.mul_add,←Nat.mul_assoc] at d
  have positive := Nat.mul_pos h u
  have le : stamp P p w i≤P*ignite (3*i) (true::z) := by
    unfold stamp elapsed
    rw [k]
    exact Nat.mul_le_mul_left P (by omega)
  have sub : P*ignite 0 w≤P*ignite (3*i) (true::z) := by
    apply Nat.mul_le_mul_left
    have y := (Flare.Focus.Path.reaches live).2
    rw [k] at y
    omega
  constructor
  · unfold Shell.date;omega
  unfold Shell.date
  change _ < P*elapsed p w (i+1)
  rw [elapsed,r,show 3*(i+1)=3*i+3 by omega,Nat.mul_sub]
  omega

end Rule30.Watched.Control.Seven.Edge.Sound.Envelope
