import Rule30.TrackPointerResult

namespace Rule30.TrackRay
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {x : Row} {p : Int} {t : Nat}

theorem east (g : ∀i,p<i → i≤p+2*t → x i=false) :
    run x t (p+t)=x p := by
  induction t generalizing p with
  | zero => simp [run]
  | succ t ih =>
    have l (k : Int) (a : p≤k) (b : k≤p+2) : run x t (k+t)=x k :=
      ih (fun i j z => g _ (by omega) (by omega))
    rw [run,step,show p+↑(t+1:Nat)-1=p+t by omega,
      show p+↑(t+1:Nat)+1=p+2+t by omega,show p+↑(t+1:Nat)=p+1+t by omega,
      l p (by omega) (by omega),l (p+1) (by omega) (by omega),
      l (p+2) (by omega) (by omega),g (p+1) (by omega) (by omega),g (p+2) (by omega) (by omega)]
    cases x p <;> rfl

theorem west (g : ∀i,p-2*t≤i → i<p → x i=false) :
    run x t (p-t)=x p := by
  induction t generalizing p with
  | zero => simp [run]
  | succ t ih =>
    have l (k : Int) (a : p-2≤k) (b : k≤p) : run x t (k-t)=x k :=
      ih (fun i j z => g _ (by omega) (by omega))
    rw [run,step,show p-↑(t+1:Nat)-1=p-2-t by omega,
      show p-↑(t+1:Nat)+1=p-t by omega,show p-↑(t+1:Nat)=p-1-t by omega,
      l p (by omega) (by omega),l (p-1) (by omega) (by omega),
      l (p-2) (by omega) (by omega),g (p-1) (by omega) (by omega),g (p-2) (by omega) (by omega)]
    cases x p <;> rfl

end Rule30.TrackRay
