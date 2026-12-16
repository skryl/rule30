import Rule30.TrackChimeAnswerLaunch

namespace Rule30.TrackChime.Answer
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (sel spread)
open FanIn (pop Spike)
open Steer.Duet (Send First read flight)
open Pulse137 (P M bank lead weight write valid Clear sig align R fits before after ender cap
  guard packed tailBits Terminal Lane Safe)

/-! Silence up to launch and exact first-symbol responses
on both the physical row and the diagnostic one-cell edit. -/

def eta (p : Pair) (j : Int) (z : Bool) :=
  delay p z+flight (!z) (j+↑(addr p z))

theorem compose {x : Row} {s : Bool} {t k : Nat} (h : First (run x t) s k)
    (u : ∀i<t,read (run x i)=none) : First x s (t+k) := by
  refine ⟨by rw [run_add];exact h.1,?_⟩
  intro i l
  by_cases e : i<t
  · exact u i e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t≤i)
  rw [run_add]
  exact h.2 j (by omega)

theorem quiet {x : Row} {j s : Int} {t : Nat}
    (l : ∀i<j,x i=Steer.wall s i) (e : ↑t<j) : read (run x t)=none := by
  have q (i : Int) (g : i≤0) : run x t i=run (Steer.wall s) t i :=
    light_cone (fun y _ _ => l y (by omega))
  rw [Steer.Duet.read,if_pos]
  rw [q _ (by omega),q _ (by omega),Steer.run_wall]
  unfold Steer.wall Steer.base;congr 2;omega

variable {x : Row} {j : Int} {p : Pair}

theorem Input.causal (h : Input x j p) (a : active p=true) (z : Bool) :
    First (event x j z) (!z) (eta p j z) := by
  have f := h.far
  have v := count p z
  apply compose ((h.send a z).arrives (by
    have : Steer.Duet.lower (!z)≤5 := by cases z <;> decide
    omega))
  intro i u
  exact Answer.quiet (h.quiet z) (by omega)

theorem Input.report (h : Input x j p) (a : active p=true) :
    First x (!(andBit p)) (7+eta p j (andBit p)) := by
  have q := h.causal a (andBit p)
  rw [h.native] at q
  apply compose q
  intro i u
  have v := h.far
  exact Answer.quiet (s:=0) (j:=j+166) (fun y l =>
    by rw [h.before _ l,Steer.wall,Int.sub_zero]) (by omega)

theorem Input.reverse (h : Input x j p) (a : active p=true) :
    First (event x j (!(andBit p))) (andBit p) (eta p j (!(andBit p))) := by
  simpa only [Bool.not_not] using h.causal a (!(andBit p))

end Rule30.TrackChime.Answer
