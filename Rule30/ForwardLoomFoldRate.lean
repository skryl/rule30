import Rule30.ForwardLoomFoldAges

/-! One rate per length, fitted against contiguous V runs of all
possible excess lengths. No input pair or tag trace enters the
choice of this rate. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (raw)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark (ref tap empty Ready Mount fitted)
open Spark.Source (program)
open Lens (factor stretch)
open ForwardLoom.Dial (Trial series seriesAt seriesClear clear sound)

variable (n : Nat)
def panel := ref (Focus.Path.seed program) empty (index n+1)
def base := stretch (panel n) 134 0
def trial (i : Nat) : Trial := ⟨3*(44*n+4*i)+1,cycle n+shift n (n-i)+budget n,false⟩
def trials := series (trial n) n
def adjust := ForwardLoom.Dial.compile (base n) (Spark.rank (index n)) (trials n)
def selected := 134+2145*adjust n
def rate := factor (selected n)
def period := 16*rate n
def limitTime := period n*budget n
def elapsed (w : Word) := period n*delay n w
def ticks (w : Word) := period n*age n w
def value (w : Word) :=
  (panel n).row (rate n*(initial n w+budget n)) (tap (panel n) (index n))

theorem windows {d : Nat} (a : 0<d) (b : d≤n) :
    ∃u,shift n d+budget n=2^(order n d)*u ∧ u%64=7 := by
  have g := small n (by omega) d
  obtain ⟨q,e,f⟩ := dyadic n a
  obtain ⟨k,p⟩ := Nat.pow_dvd_pow 2 g
  rw [Nat.pow_add,Nat.mul_assoc,show 2^6=64 by decide] at p
  exact ⟨q+64*k,by rw [e,budget,p,Nat.mul_add],by omega⟩

theorem clearAll : clear (trials n) (Spark.rank (index n)) := by
  unfold trials
  apply seriesClear
  · intro i l
    have p : 3*(44*n+4*i)+1=order n (n-i) := by unfold order interval;omega
    have g := small n (by omega) (n-i)
    obtain ⟨u,e,f⟩ := windows n (by omega : 0<n-i) (by omega)
    obtain ⟨k,q⟩ := Nat.pow_dvd_pow 2 (by omega : order n (n-i)+1≤3*index n+4)
    rw [Nat.pow_succ 2 (order n (n-i)),Nat.mul_assoc] at q
    unfold ForwardLoom.Dial.Trial.valid
    simp only [trial,p,Spark.rank]
    exact ⟨by omega,2*k+u,by rw [Nat.add_assoc,e,cycle,q,Nat.mul_add],by omega⟩
  intro i j l
  change 3*(44*n+4*i)+1<3*(44*n+4*j)+1
  omega

theorem composite : rate n=factor 134*factor (adjust n) := by
  unfold rate selected factor;omega

theorem multiple (w : Word) : 143∣elapsed n w := by
  rw [elapsed,period,composite]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (by decide : 143∣factor 134) _) _) _

theorem positive : 0<period n := by unfold period rate factor;omega

theorem sum {w : Word} (u : 0<n) (e : w.length=size n) :
    elapsed n w+ticks n w=limitTime n := by
  rw [elapsed,ticks,limitTime,←Nat.mul_add,finish n u e]

theorem prepared {d : Nat} (l : d≤index n) : Ready empty (panel n) d :=
  fitted _ _ (by omega)

theorem on {w : Word} (l : initial n w=cycle n) : value n w=true := by
  have h := (prepared n (Nat.le_refl _)).stretch (selected n) 0 []
  rw [tap,Lens.tap,Lens.row,Rotor.Front.Pair.Compass.Queue.vacant] at h
  rw [value,l,Nat.mul_add,Nat.add_comm,Nat.mul_comm (rate n) (cycle n),tap,cycle]
  rw [(panel n).periodic _ _ _ _ ((panel n).decreasing (by unfold Spark.rank;omega))]
  exact h

theorem off {w : Word} {d : Nat} (a : 0<d) (l : d≤n)
    (e : initial n w=cycle n+shift n d) : value n w=false := by
  have h := sound (base n) (Spark.rank (index n)) (clearAll n)
    (trial n (n-d)) (seriesAt _ (by omega : n-d<n))
  rw [ForwardLoom.Dial.read,base,Lens.row,Lens.tap,←Nat.mul_assoc] at h
  simp only [trial,show n-(n-d)=d by omega] at h
  rw [value,e,composite]
  exact h

theorem chosen {b c : Nat} {s : Cadence.Flags} (h : Valid n b s) (l : c≤n) :
    value n (input n b c s)=true ↔ b≤c := by
  have g := phase n h l
  obtain a|a : b≤c ∨ c<b := by omega
  · rw [show b-c=0 by omega,shift,show diff 0=0 from rfl,Nat.mul_zero,Nat.add_zero] at g
    exact iff_of_true (on n g) a
  have := h.le
  exact iff_of_false (by rw [off n (by omega : 0<b-c) (by omega) g];decide) (by omega)

theorem power : (panel n).P=2^4 := rfl

def mount : Mount where
  ref := panel n
  exponent := 4
  power := power n
  t := limitTime n
  command := index n

theorem room : Focus.origin (panel n) (Glass.right program) := by
  have a : Focus.origin (Focus.Path.seed program) (Glass.right program) := Focus.room (raw program)
  exact ⟨a.1,fun i hi => Focus.blank _ _ a _ _ hi⟩

end Rule30.ForwardLoom.Fold
