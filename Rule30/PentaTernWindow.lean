import Rule30.PentaTernLimit

namespace Rule30.Penta.Tern
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (eval compose)
open Cord (Ready symbol record beam)
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
variable {α Q : Type} {s : Digit} {q b c : Bool} {x : Row}
variable [DecidableEq Q] {p : Program Q}
variable {S : List (Label Q)} {a : Slot Q} {L : Tape Q}
variable {s₀ : Two.Config Q} {f : Points Q}

theorem truthful (h : Covers S) (p : Program Q) (s : Two.Config Q) (n : Nat)
    (east : Row) (j : Nat) (l : j<n) :
    feed p S s (prepared p S s n east) j=(play p S s j).2 := by
  by_cases r : j<(start s).length
  · rw [feed,dif_pos r,entry _ _ _ j r]
  let d := (start s).length
  let k := (j-d)/3
  let i := (j-d)%3
  have e : j=d+3*k+i := by omega
  have u := nonempty s
  have lt : k<n := by omega
  have g : i<3 := by omega
  funext a
  rw [e,delayed _ _ _ _ k i g a,carry _ _ _ k i g]
  dsimp only [out,circuit]
  rw [lookup _ _ _ i g a]
  exact prior p S s n east k lt _ (portBound h p i g a)

/-- Every finite prefix of the delay equations can be realized by a
finite preparation. The word used for the west depends on n and
already contains the first n visits. -/
theorem provision (h : Covers S) (p : Program Q) (s : Two.Config Q) (n : Nat)
    (east : Row) (j : Nat) (l : j<n) (i : Nat) (u : i<(pins p S).length) :
    let x := prepared p S s n east
    pin x (ticks p S*j+i)=sample (feed p S s x j) (pins p S)[i] := by
  dsimp only
  rw [truthful h p s n east j l,prepared,readCommand,fillAt _ _ _ n j l i u]
  rfl


theorem expired (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (n : Nat) (east : Row) (k : Nat) (l : ticks p S*n≤k) :
    pin (prepared p S s n east) k=false := by
  rw [prepared,readCommand,List.getElem?_eq_none (by rwa [fillLength])]
  rfl

theorem background (p : Program Q) (S : List (Label Q)) (s : Two.Config Q)
    (n : Nat) (east : Row) (i : Int) (l : i< -939-633*↑(ticks p S*n)) :
    prepared p S s n east i=Recurrent.ground (i-92) := by
  exact presetWest _ _ i (by rwa [fillLength])


end Rule30.Penta.Tern
