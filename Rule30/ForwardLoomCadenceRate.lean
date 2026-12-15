import Rule30.ForwardLoomCadenceAges

/-! Give the dial a base factor of 2145, a multiple of 143
congruent to one modulo sixteen. All prefixes will advance the
preinstalled board by whole periods of the exterior. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (raw)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (ref tap rank empty Ready Mount fitted header)
open Spark.Source (program)
open Dial (Trial compile series seriesClear seriesAt sound)
open Lens (factor stretch)

variable (n : Nat)
def panel := ref (Focus.Path.seed program) empty (index n+1)
def base := stretch (panel n) 134 0
def negative (j : Nat) : Trial := ⟨order n j,initial n (tail n j)+budget n,false⟩
def rows := series (negative n) (n+1)
def adjust := compile (base n) (rank (index n)) (rows n)
def selected := 134+2145*adjust n
def rate := factor (selected n)
def period := 16*rate n
def total := period n*budget n
def elapsed (u : Word) := period n*delay u
def ticks (u : Word) := period n*age n u
def value (v : Word) :=
  (panel n).row (rate n*(initial n v+budget n)) (tap (panel n) (index n))

theorem clear : Dial.clear (rows n) (rank (index n)) := by
  unfold rows
  apply seriesClear
  · intro i l
    have g := Spark.Source.small n i l
    exact ⟨show order n i+4≤rank (index n) by unfold rank index order;omega,sample n l⟩
  intro i j h
  change order n i<order n j
  unfold order Spark.Source.order Spark.Source.countU
  omega

theorem composite : rate n=factor 134*factor (adjust n) := by
  unfold rate selected factor;omega

theorem multiple (u : Word) : 143∣elapsed n u := by
  rw [elapsed,period,composite]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (by decide : 143∣factor 134) _) _) _

theorem positive : 0<period n := by unfold period rate factor;omega

theorem sum {u : Word} (h : u.length=span n) :
    elapsed n u+ticks n u=total n := by
  rw [elapsed,ticks,total,←Nat.mul_add,finish n h]

theorem prepared {i : Nat} (l : i≤index n) : Ready empty (panel n) i :=
  fitted _ _ (by omega)

theorem on : value n (tail n (n+1))=true := by
  have h := (prepared n (Nat.le_refl _)).stretch (selected n) 0 []
  rw [tap,Lens.tap,Lens.row,Rotor.Front.Pair.Compass.Queue.vacant] at h
  rw [value,arrival];exact h

theorem off {j : Nat} (l : j<n+1) : value n (tail n j)=false := by
  have h := sound (base n) (rank (index n)) (clear n) (negative n j) (seriesAt _ l)
  rw [Dial.read,base,Lens.row,Lens.tap,←Nat.mul_assoc] at h
  rw [value,composite]
  exact h

theorem chosen {j : Nat} (l : j≤n+1) : value n (tail n j)=true ↔ j=n+1 := by
  rcases Nat.lt_or_eq_of_le l with h|h
  · rw [off n h]
    simp [Nat.ne_of_lt h]
  subst j;exact iff_of_true (on n) rfl

theorem dyadic : (panel n).P=2^4 := rfl

def mount : Mount where
  ref := panel n
  exponent := 4
  power := dyadic n
  t := total n
  command := index n

theorem room : Focus.origin (panel n) (Glass.right program) := by
  have a : Focus.origin (Focus.Path.seed program) (Glass.right program) :=
    Focus.room (raw program)
  exact ⟨a.1,fun i hi => Focus.blank _ _ a _ _ hi⟩

end Rule30.ForwardLoom.Cadence
