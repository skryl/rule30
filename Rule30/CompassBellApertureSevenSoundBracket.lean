import Rule30.CompassBellApertureSevenSoundLoad

/-! A candidate clock range comes from the first generated
population. Every nonempty power-of-two bracket has its own
candidate command. No later source simulation is used to find it. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open SparseTag (Bits)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path renaming state → sourceAt, live → sourceLive

def top (d : Nat) := 2^(d+1)
def bracket (w : Bits) := (number w-1).log2
def Bound (k d : Nat) := 2^d<k ∧ k≤top d
def index (n d : Nat) := length n+commands (d+1)
def trial (w : Bits) := index w.length (bracket w)
def maxBracket (n : Nat) := (n+1).log2

theorem brackets (w : Bits) : Bound (number w) (bracket w) := by
  have h := range w
  have l := Nat.log2_self_le (n:=number w-1) (by omega)
  have u := Nat.lt_log2_self (n:=number w-1)
  unfold Bound top bracket;omega

theorem bounded (w : Bits) : bracket w≤maxBracket w.length := by
  have h := range w
  rw [maxBracket,Nat.le_log2 (by omega)]
  have z := (brackets w).1
  omega

theorem exactBracket {k d : Nat} (h : Bound k d) : Power k ↔ k=top d := by
  constructor
  · rintro ⟨i,rfl⟩
    have g := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h.1
    exact Nat.le_antisymm h.2 (Nat.pow_le_pow_right (by decide) g)
  intro e;exact ⟨_,e⟩

theorem choose (w : Bits) : Power (number w) ↔ number w=top (bracket w) :=
  exactBracket (brackets w)

theorem terminal {w : Bits} (h : Power (number w)) :
    Stops (ready w) (trial w) := accepted w ((choose w).mp h)

theorem liveTo (w : Bits) : sourceLive program (raw w) (trial w) := by
  by_cases h : Power (number w)
  · exact (terminal h).2
  exact fun i _ => (rejected w h).1 i

theorem firstPass (w : Bits) :
    sourceAt program (raw w) (length w.length)=active (number w) := loading w

theorem atTrial (w : Bits) :
    CTS.halted (sourceAt program (raw w) (trial w)) ↔ Power (number w) :=
  ⟨fun h => (decision w).mp ⟨_,h⟩,fun h => (terminal h).1⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
