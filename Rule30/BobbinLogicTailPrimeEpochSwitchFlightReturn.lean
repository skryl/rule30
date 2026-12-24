import Rule30.BobbinLogicTailPrimeEpochSwitchFlightLoad

/-! The entire finite prefix, including all the ordinary ticks used by
the incoming causal path, repeats with a period independent of the pin,
the instructions, and the unused suffix. -/

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight
open WriteChain (Wave Landing Commands Path)
open EpochCycle.Port (Returns)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option Elab.async false

theorem repeats (u : Tape) (m : Nat) : Returns (row false u) m (2^m*12) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    intro z hz
    have h := (layout false u).1
    rw [h z (by omega),h.stays 12 z (by omega)]
    rfl
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^m) 2,Nat.mul_assoc]
    exact ih.extend

def period (r n : Nat) := 2^(37+(r+2*n)+1)*12

theorem positive (r n : Nat) : 0<period r n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)

def session (w : Wave) (r n k : Nat) : Wave :=
  fun c t => w c (t+period r n*k)

variable {a b x y tail : Tape} {r s n : Nat}

theorem replay (k : Nat) :
    let w := play a b r s n x y tail
    WriteChain.Same w (session w r n k) (r+2*n) := by
  dsimp only
  intro c t j hj
  let u := supply a b r s n x y tail c
  have h := ((repeats u (37+(r+2*n)+1)).times k).phase t
  have e := h (-↑(37+j:Nat)) (by omega)
  rw [←Ruler.add] at e
  exact e

theorem sessionFollows (k : Nat) :
    WriteChain.Follows (session (play a b r s n x y tail) r n k) := by
  intro c t j
  rw [session,show t+1+period r n*k=t+period r n*k+1 by omega]
  exact follows c _ j

/-- The actual physical coordinate of each requested ray at every
tick of every session. No rows are reset between sessions. -/
theorem site (k : Nat) (c : Bool) (t j : Nat) :
    let u := supply a b r s n x y tail c
    let btime := t+period r n*k
    session (play a b r s n x y tail) r n k c t j =
      Rule30.run (row false u) btime (↑btime-↑(37+j:Nat)) := raw _ _ _ _

variable {pin bound : Nat} {es : List WriteChain.Event}

/-- The path and all commands appear on the same run. The polarity
of the arriving bit agrees with the untouched reference pair. -/
theorem sessionReady (h : Landing (wave a b) pin bound es r s) (l : 1≤r) (k : Nat) :
    let w := session (play a b r s n x y tail) r n k
    Path w pin es ⟨r,s⟩ ∧ (∀c,w c s r=wave a b c s r) ∧ Commands w r s n x y := by
  let v := play a b r s n x y tail
  have e : WriteChain.Same v (session v r n k) (r+2*n) := replay k
  have d : WriteChain.Same (wave a b) (session v r n k) r :=
    fun c t j hj => (earlier c t j hj).trans (e c t j (by omega))
  refine ⟨h.path.transfer d,fun c => (d c _ _ (by omega)).symm,?_⟩
  intro c i hi
  change session v _ _ _ _ _ _ = _ ∧ session v _ _ _ _ _ _ = _
  rw [←e _ _ _ (by omega),←e _ _ _ (by omega)]
  exact commands h l c i hi

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed.Flight
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
