import Rule30.FlareRepeatClock

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false

def date (b : Bool) := Binary.elapsed loop [b]
def tape (b : Bool) := state loop [b]

theorem grows (k : Nat) : tape true k=CTS.initial loop [true] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tape,Focus.Path.successor,←tape,ih];rfl

theorem marked (k : Nat) : (tape true k).tape=[true] := by rw [grows];rfl

theorem ongoing (k : Nat) : live loop [true] k := by
  intro i _ e
  change (tape true i).tape=[] at e
  rw [marked] at e
  contradiction

theorem scale (k : Nat) : date true k=2^k*9-9 := by
  rw [date,Binary.elapsed,←tape,marked]
  rfl

theorem control : (tape false 1).tape=[] ∧ date false 1=3 := by decide +kernel

theorem firstSteps : date true 0=0 ∧ date true 1=9 ∧ date true 2=27 := by decide +kernel

theorem nextRead (b : Bool) (k : Nat) (e : live loop [b] (k+1)) :
    let u := date b k
    let c := clock b
    let s := tape b k
    Binary.State c s u ∧ Binary.parse c 1 (c.row u) k s.tape=true ∧
      ∃ t, 0<t ∧ (∀ d, Binary.Move c (Fast.shape loop) (c.row u) d ↔ d=t) ∧
        u+t=date b (k+1) ∧ Binary.State c (CTS.next s) (u+t) :=
  Binary.move (loaded b) rfl e

theorem child : (tape true 1).tape=[true] ∧
    Binary.parse (clock true) 1 ((clock true).row 9) 1 [true]=true ∧
    run (board true) 9 ((clock true).tap 2+↑(9:Nat))=true := by
  have h := (nextRead true 1 (ongoing 2)).2.1
  rw [marked,firstSteps.2.1] at h
  exact ⟨marked 1,h,by rw [←physical];exact childPin⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Repeat
