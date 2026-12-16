import Rule30.CopperPhase
import Rule30.WatchHeadCanalFrontierWindow

/-! A true packet bounds every future position of a complete clock
half-line, including positions where no receiver was installed.
The bound comes from comparing packet arrivals at an arbitrarily
distant common station with the fastest possible new contact. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d e : Int} {p T : Nat}

theorem lined (h : Lower x d 4) (g : Lower (run x T) e p) :
    ∃ k : Int, e=d+41*k ∧ (↑p+k-↑T)%13=4 := by
  have a := (phase (T:=0) (x:=x) h g).mp ⟨0,fun _ _ => rfl⟩
  unfold phaseKey at a
  refine ⟨(e-d)/41,by omega,by omega⟩

theorem speed (h : Coupler.Panel x d) (a : x (d+31)=false)
    (g : Lower (run x T) e p) {k : Int} (v : e=d+41*k) :
    ↑T+129*k ≤ 62+↑((p+12)%13) := by
  let j : Fin 13 := ⟨(p+12)%13,by omega⟩
  have w : Lower (run x T) e (j.val+1) := g.phase (by unfold j;dsimp;omega)
  let n := T+(-k).toNat+1
  let m := (↑n+k-1).toNat
  have z : ↑m=↑n+k-1 := by unfold m n;omega
  have b := (h.send a n).1.1
  rw [show 72+129*n=T+(72+129*n-T) by unfold n;omega,run_add,
    show d-41*↑n=e-41*↑(m+1:Nat) by omega] at b
  have l := Nat.le_of_not_gt (fun u => Frontier.guarded w m _ u b)
  unfold Frontier.interval j at l
  dsimp at l
  unfold n at *
  omega

theorem cannotFollow (h : Coupler.Panel x d) (a : x (d+31)=false)
    (g : Lower (run x T) e p) : e≤d := by
  obtain ⟨k,v,_⟩ := lined h.1 g
  have u := speed h a g v
  omega

end Rule30.Copper
