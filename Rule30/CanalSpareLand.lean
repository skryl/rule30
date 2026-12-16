import Rule30.CanalSpareRoad

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision.Wire
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
set_option Elab.async false
variable (s : Wire) (b : Bool)

/-! The last step inverts the disjunction and preserves the
entire Canal panel. Both statements are independent of the suffix. -/
theorem landing {t : Nat} {x : Row} (h : t+1=s.span) (a : s.Holds b t x) :
    Coupler.Panel (Rule30.step x) s.hub ∧ Rule30.step x (s.hub+31)= !b := by
  have l : s.lead t=s.hub+31 := by unfold lead tip;omega
  have m : s.road t (s.hub+30)=true := by
    rw [show s.hub+30=s.tip-2*↑s.span+↑t by unfold tip;omega]
    exact (s.bed t (by omega)).1
  have e : Coupler.Panel (Rule30.step (s.road t)) s.hub := by
    change Coupler.Panel (run (s.board false) (t+1)) s.hub
    rw [h,←s.installed,←run_add]
    exact s.panel false
  constructor
  · apply e.free
    intro i hi
    by_cases k : i=s.hub+30
    · rw [k,Rule30.step,Rule30.step,a.1 _ (by omega),a.1 _ (by omega),m]
      simp [localRule]
    rw [Rule30.step,Rule30.step,a.1 _ (by omega),a.1 _ (by omega),a.1 _ (by omega)]
  rw [Rule30.step,show s.hub+31-1=s.hub+30 by omega,a.1 _ (by omega),m,localRule,←l,a.2]
  cases b <;> rfl

theorem transmit {t : Nat} {x : Row} (h : t<s.span) (a : s.Holds b t x) :
    Coupler.Panel (run x (s.span-t)) s.hub ∧
      run x (s.span-t) (s.hub+31)= !b := by
  suffices ∀k, t+k+1=s.span →
      Coupler.Panel (run x (k+1)) s.hub ∧ run x (k+1) (s.hub+31)= !b by
    rw [show s.span-t=s.span-t-1+1 by omega]
    exact this _ (by omega)
  intro k
  induction k generalizing t x with
  | zero =>
    intro e
    exact s.landing b e a
  | succ k ih =>
    intro e
    have z := (s.forward b (by omega) a).1
    rw [show k+1+1=1+(k+1) by omega,run_add]
    exact ih (by omega) z (by omega)

theorem flightState {x : Row} (a : s.Holds b 0 x) (t : Nat) (h : t<s.span) :
    s.Holds b t (run x t) ∧
    run x t (s.lead t)=x (s.lead 0) ∧
    (0<t → run x t (s.lead t+1)=b) := by
  induction t with
  | zero => exact ⟨a,rfl,by omega⟩
  | succ t ih =>
    obtain ⟨g,j,_⟩ := ih (by omega)
    obtain ⟨k,r,u⟩ := s.forward b h g
    exact ⟨k,r.trans j,fun _ => u⟩

theorem leading {t : Nat} {x : Row} (a : s.Holds b t x)
    {y : Row} {d : Bool} (f : ∀i<s.lead t,y i=x i)
    (g : (y (s.lead t) || y (s.lead t+1))=d) :
    s.Holds d t y := ⟨fun _ hi => (f _ hi).trans (a.1 _ hi),g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision.Wire
