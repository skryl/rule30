import Rule30.ForwardLoomPivotList

/-! One period, one header, one calibrated tap, one absolute
opening date and one receiver location at each length. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (raw)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (ref tap empty Ready Mount fitted)
open Spark.Source (program)
open Lens (factor stretch)

variable (n : Nat)
def panel := ref (Focus.Path.seed program) empty (index n+1)
def base := stretch (panel n) 134 0
def adjust := Dial.compile (base n) (Spark.rank (index n)) (trials n n)
def selected := 134+2145*adjust n
def rate := factor (selected n)
def period := 16*rate n
def total := period n*budget n
def elapsed (i : Nat) (u : Word) := period n*delay n i u
def ticks (i : Nat) (u : Word) := period n*age n i u
def value (i : Nat) (v : Word) :=
  (panel n).row (rate n*(initial n i v+budget n)) (tap (panel n) (index n))

theorem composite : rate n=factor 134*factor (adjust n) := by
  unfold rate selected factor;omega

theorem multiple (i : Nat) (u : Word) : 143∣elapsed n i u := by
  rw [elapsed,period,composite]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (by decide : 143∣factor 134) _) _) _

theorem positive : 0<period n := by unfold period rate factor;omega

theorem sum {i : Nat} {u : Word} (h : u.length=span n i) (l : i≤n) :
    elapsed n i u+ticks n i u=total n := by
  rw [elapsed,ticks,total,←Nat.mul_add,finish n h l]

theorem prepared {d : Nat} (l : d≤index n) : Ready empty (panel n) d :=
  fitted _ _ (by omega)

theorem on {i : Nat} (l : i≤n) : value n i (tail n i i)=true := by
  have h := (prepared n (Nat.le_refl _)).stretch (selected n) 0 []
  rw [tap,Lens.tap,Lens.row,Rotor.Front.Pair.Compass.Queue.vacant] at h
  rw [value,clicked n l,Nat.mul_add,Nat.add_comm,Nat.mul_comm (rate n) (cycle n),tap,cycle]
  rw [(panel n).periodic _ _ _ _ ((panel n).decreasing (by unfold Spark.rank;omega))]
  exact h

theorem off {i j : Nat} (l : i≤n) (b : j<i) : value n i (tail n i j)=false := by
  have h := Dial.sound (base n) (Spark.rank (index n)) (clear n (Nat.le_refl _))
    (trial n i j) (contains n b l)
  rw [Dial.read,base,Lens.row,Lens.tap,←Nat.mul_assoc] at h
  rw [value,composite]
  exact h

theorem chosen {i j : Nat} (l : i≤n) (b : j≤i) : value n i (tail n i j)=true ↔ j=i := by
  rcases Nat.lt_or_eq_of_le b with h|h
  · rw [off n l h];simp [Nat.ne_of_lt h]
  subst j;exact iff_of_true (on n l) rfl

theorem dyadic : (panel n).P=2^4 := rfl

def mount : Mount where
  ref := panel n
  exponent := 4
  power := dyadic n
  t := total n
  command := index n

theorem room : Focus.origin (panel n) (Glass.right program) := by
  have a : Focus.origin (Focus.Path.seed program) (Glass.right program) := Focus.room (raw program)
  exact ⟨a.1,fun i hi => Focus.blank _ _ a _ _ hi⟩

end Rule30.ForwardLoom.Pivot
