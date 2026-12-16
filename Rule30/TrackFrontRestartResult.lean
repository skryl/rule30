import Rule30.TrackFrontRestartPath
import Rule30.TrackFrontRestartCheck

namespace Rule30.TrackFront.Restart
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open QueueVeto.FuseTrack.Splice (pack left right)
open Coupler.Wicket (Ready Gate fire Low)
open Decision (Prefix)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 440000

/-! No quiet run avoids the same raw four-cell prefix forever.
This says nothing about repetition of the rest of the row. -/

variable {x : Row} {a : Int}

theorem deadline (g : Ready x a) : Found x a 31 := by
  apply soon checked 30 g
  intro _
  unfold score
  exact Nat.le_trans (bounded checked) (Nat.le_of_eq peak)

theorem window (g : Ready x a) (n : Nat) (h : ∀k,k<n+32 → ¬Low x a k) :
    ∃k,n≤k ∧ k≤n+31 ∧ word (run x (11*k)) a 4=10 := by
  have e := Coupler.Wicket.before g (k:=n) (fun j l => h j (by omega))
  obtain ⟨k,v,r,y⟩ := deadline e
  have z : ¬Low (run x (11*n)) a k := by
    have d := h (n+k) (by omega)
    rw [Low,Nat.mul_add,run_add] at d
    exact d
  refine ⟨n+k,by omega,by omega,?_⟩
  rw [Nat.mul_add,run_add]
  exact y.resolve_left z

theorem returnWord (g : Ready x a) (h : ∀k,¬Low x a k) (n : Nat) :
    ∃k,n<k ∧ k≤n+32 ∧ word (run x (11*k)) a 4=10 := by
  obtain ⟨k,v,u,f⟩ := window g (n+1) (fun j _ => h j)
  exact ⟨k,by omega,by omega,f⟩

end Rule30.TrackFront.Restart
