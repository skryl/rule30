import Rule30.TrackSpoolDuoTwinRun
import Rule30.LampStopBankTwinResult

/-! Two distinct interventions on the same installed Twin row.
The western change drives the physical detector. The eastern one
changes the branch bit of the full command observer. -/
namespace Rule30.TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop Bank.TwinGate
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  {u v : Twin.Bank}

theorem choices (l : Twin.Fit s u) (r : Twin.Fit s v) (h : Twin.mode (p s.pc)=.prefix) :
    let w := Twin.load s.pc u v
    let n := w.length
    let x := row p w
    let b := pin x n u.length
    Strike.Responds (Twin.symbols _ ) (Twin.controller p) w x (anchor p n) b ∧
    b=tested p s ∧
    (∀i,altered x n u.length (Bank.tick (n+u.length)) i≠run x (Bank.tick (n+u.length)) i ↔
      i=Bank.site (2*n) (n-u.length)) ∧
    Bank.endPair (run x) n=⟨false,b⟩ ∧ Bank.endPair (altered x n u.length) n=⟨true,!b⟩ ∧
    (∀t,detector.fires (run x t) ↔ t=date n ∧ p (Twin.dest s.pc b (p s.pc))=.halt) ∧
    (∀t,detector.fires (altered x n u.length t) ↔
      t=date n ∧ p (Twin.dest s.pc (!b) (p s.pc))=.halt) := by
  have e : Twin.Holds s (Twin.load s.pc u v) := ⟨u,v,l,r,rfl⟩
  have a := Bank.TwinGate.observed p s l r h (down p s e h)
  refine ⟨?_,a⟩
  dsimp only
  rw [a.1]
  exact causal p s (east p _) e h

end Rule30.TrackSpool.Duo.Twins
