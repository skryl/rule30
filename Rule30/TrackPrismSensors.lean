import Rule30.TrackPrismTrial

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

/-- Sample one physical center immediately before each possible loss.
High on a live one closes the first gate. If it stays open, a high on
a live zero closes the second gate. -/
def sense (u : Word) (j a : Nat) := center u a (depth u (j+1)-1)

def alarm (u : Word) (j A : Nat) :=
  let a := probe j A
  !sense u j a && !sense u (j+1) a

def bit : Word → Bool
  | [] => false
  | b::_ => b

theorem sensor (u : Word) (j : Nat) (v : Word) (k : Nat) (l : k≤j+after v) :
    sense u k (probe j (launch j v))=decide (k=j+after v) := by
  have z := TrackStripe.far u k
  rw [sense]
  by_cases p : k=j+after v
  · rw [decide_eq_true p]
    exact barrier u (positive ..) (contact ..) (by rw [←p];omega)
  have g := TrackStripe.growing u (show k+1<j+after v+1 by omega)
  rw [decide_eq_false p]
  exact early u (positive ..) (contact ..) (by omega)

theorem firstGate (u : Word) (j : Nat) (v : Word) :
    sense u j (probe j (launch j v))=bit v := by
  rw [sensor u j v j (by omega)]
  cases v with
  | nil => simp [after,bit]
  | cons b v => cases b <;> simp [after,bit]

theorem secondGate (u : Word) (j : Nat) (v : Word) :
    alarm u j (launch j v)=true ↔ v=[] := by
  simp only [alarm,firstGate]
  cases v with
  | nil =>
    rw [sensor _ _ _ _ (by rw [after];omega)]
    simp [after,bit]
  | cons b v =>
    cases b
    · rw [sensor _ _ _ _ (by rw [after];omega)]
      simp [after,bit]
    simp [bit]

theorem authentic (u : Word) (j : Nat) (v : Word) :
    alarm u j (launch j v)=true ↔ OpenTo u (probe j (launch j v)) (depth u (j+2)) := by
  rw [secondGate,admits]

end Rule30.TrackPrism
