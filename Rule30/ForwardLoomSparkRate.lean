import Rule30.ForwardLoomSparkGap

/-! One common dilation preserves every calibrated empty tap.
Select it once per length, using the earlier departure orders
to suppress a spurious high on out-of-phase inputs. -/
namespace Rule30.ForwardLoom.Spark
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Lens (factor stretch)

theorem Ready.stretch {f : Rule} {c : Clock} {i : Nat} (h : Ready f c i) (m e : Nat) :
    Ready f (Lens.stretch c m e) i := by
  intro w
  rw [tap,Lens.tap,Lens.row,Lens.extra,c.periodic _ _ _ _ (c.decreasing (by unfold rank;omega))]
  exact h w

namespace Source
open Dial (Trial compile series seriesClear seriesAt sound)

variable (n : Nat)
def panel := ref (Focus.Path.seed program) empty (index n+1)
def negative (j : Nat) : Trial := ⟨order n j,launch 0 (input n j)+age n,false⟩
def rows := series (negative n) (n+1)
def selected := compile (panel n) (rank (index n)) (rows n)
def rate := factor (selected n)
def ticks := 16*rate n*age n
def value (e : Nat) := (panel n).row (rate n*(e+age n)) (tap (panel n) (index n))

theorem valid : Dial.clear (rows n) (rank (index n)) := by
  unfold rows
  apply seriesClear
  · intro i l
    have g := small n i l
    exact ⟨show order n i+4≤rank (index n) by unfold rank;omega,sample n i l⟩
  intro i j h
  change order n i<order n j
  unfold order countU
  omega

theorem prepared {i : Nat} (l : i≤index n) : Ready empty (panel n) i :=
  fitted _ _ (by omega)

theorem on : value n (launch 0 (full n))=true := by
  have h := (prepared n (Nat.le_refl _)).stretch (selected n) 0 []
  rw [tap,Lens.tap,Lens.row,Rotor.Front.Pair.Compass.Queue.formula,show Rotor.Front.Pair.Compass.Queue.body []+1=1 from rfl,Nat.mul_one] at h
  have a := arrival n
  rw [value,a]
  exact h

theorem off {j : Nat} (l : j<n+1) : value n (launch 0 (input n j))=false :=
  sound (panel n) (rank (index n)) (valid n) (negative n j) (seriesAt _ l)

theorem chosen {j : Nat} (l : j≤n+1) : value n (launch 0 (input n j))=true ↔ j=n+1 := by
  rcases Nat.lt_or_eq_of_le l with h|h
  · rw [off n h]
    simp [Nat.ne_of_lt h]
  subst j
  exact iff_of_true (on n) rfl

theorem dyadic : (panel n).P=2^4 := rfl

end Source
end Rule30.ForwardLoom.Spark
