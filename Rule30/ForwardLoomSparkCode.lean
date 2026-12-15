import Rule30.ForwardLoomSparkGuard

/-! One finite Rule 30 encoding. The age, raw period, opening and all
other calibration are selected by length. The actual word contributes
only its starting Queue launch. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (shape raw)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Lens (factor)

variable (n : Nat)

def mount : Mount where
  ref := panel n
  exponent := 4
  power := dyadic n
  t := ticks n
  command := index n

def clock (e : Nat) := (mount n).clock (selected n) e
def code := Mount.encode (fun N => mount (recover N)) (fun N => selected (recover N))
  (Glass.right program)

theorem room : Focus.origin (panel n) (Glass.right program) := by
  have a : Focus.origin (Focus.Path.seed program) (Glass.right program) :=
    Focus.room (raw program)
  exact ⟨a.1,fun i hi => Focus.blank _ _ a _ _ hi⟩

theorem installed (w : Word) (l : w.length=size n) :
    code.row w=(mount n).physical (factor (selected n)*launch 0 w) := by
  have h : Focus.origin (mount (recover w.length)).ref (Glass.right program) :=
    room (recover w.length)
  have g := Mount.encoded (Glass.right program) (fun N => mount (recover N))
    (fun N => selected (recover N)) w h
  dsimp only at g
  rw [l,recovers] at g
  exact g

theorem encoded (w : Word) (l : w.length=size n) :
    code.row w=(clock n (launch 0 w)).x :=
  (installed n w l).trans ((mount n).wrapper (selected n) (launch 0 w)).symm

theorem period (e : Nat) : (clock n e).P=16*rate n := by
  rw [clock,Mount.rateAt]
  change (panel n).P*rate n=_
  rw [dyadic]

theorem loaded (e : Nat) : (clock n e).Loaded program :=
  ((mount n).saved (selected n) e (shape program).sum).trans
    (header (Focus.literal program) empty (index n+1))

theorem localAt (e : Nat) {i : Nat} (l : i≤index n) : Local empty (clock n e) i :=
  (mount n).light (selected n) e l (prepared n l)

theorem located (e : Nat) : tap (clock n e) (index n)+↑(ticks n)=probe (ticks n) :=
  (mount n).point (selected n) e

theorem opening (w : Word) (l : w.length=size n) : Gate (code.row w) (ticks n) := by
  rw [installed n _ l]
  exact (mount n).opening _

theorem actual (w : Word) (l : w.length=size n) :
    run (code.row w) (ticks n) (probe (ticks n))=value n (launch 0 w) := by
  have z : (mount n).t=(mount n).ref.P*(rate n*age n) := by
    change ticks n=(panel n).P*_
    rw [dyadic,ticks,Nat.mul_assoc]
  have g := (mount n).contact (rate n*launch 0 w) z
  rw [←Nat.mul_add] at g
  rw [installed n _ l]
  exact g

end Rule30.ForwardLoom.Spark.Source
