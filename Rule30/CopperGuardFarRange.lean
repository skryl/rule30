import Rule30.CopperGuardFarTravel
import Rule30.CopperGuardStampPulse
/-! Compare the stationary stamp detector with the propagation
lower bound at the most distant allowed position. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

variable {x : Row} {a i : Int} {t k n : Nat}

def station (i : Int) (n : Nat) : Test := fun x t =>
  n+19≤t ∧ GuardStamp.pulse x i n (t-(n+19))=true

theorem fixed (i : Int) (n : Nat) : Watches (i-1) (station i n) := by
  rintro x t ⟨l,p⟩ y g
  refine ⟨l,?_⟩
  have r : GuardStamp.Same (GuardStamp.record (run x) i (t-(n+19)))
      (GuardStamp.record (run y) i (t-(n+19))) (n+19) := by
    intro u h
    unfold GuardStamp.record GuardStamp.sample
    rw [g _ (by omega) _ (by omega),g _ (by omega) _ (by omega)]
  unfold GuardStamp.pulse at *
  rwa [←GuardStamp.finite r]

theorem range (h : Ready x a) (e : FirstLow x a k) (b : a+3≤i) (w : i≤a+↑n) :
    station i n x (11*k+(n+19)) ∧ ∀t<11*k+(n+19),¬station i n x t := by
  obtain ⟨p,l⟩ := GuardStamp.first h e b w
  refine ⟨⟨by omega,?_⟩,?_⟩
  · rwa [Nat.add_sub_cancel]
  rintro t u ⟨_,v⟩
  exact Bool.false_ne_true ((l _ (by omega)).symm.trans v)

theorem distance (h : Ready x a) (e : FirstLow x a 0) (l : 3≤n) :
    let i := a+↑n
    station i n x (n+19) ∧ ¬station i n (veto x a) (n+19) ∧
      ∀f,Watches (i-1) f → ∀t, f x t → ¬f (veto x a) t → n≤t+4 := by
  intro i
  have p := (range (i:=i) (n:=n) h e (by unfold i;omega) (by unfold i;omega)).1
  refine ⟨by simpa using p,?_,?_⟩
  · rintro ⟨_,v⟩
    have r := GuardStamp.edit (i:=i) (n:=n) h e (by unfold i;omega) (by unfold i;omega)
    simp only [Nat.sub_self] at v
    exact Bool.false_ne_true (r.symm.trans v)
  intro f o t g b
  have r := latency e o g b
  unfold i at r;omega

end Rule30.Copper.GuardFar
