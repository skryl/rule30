import Rule30.CopperMinuetMirror

/-! The diagnostic veto edits just the actual returning head. The intact width-only board has a stationary first report before its next command. The edited board has none. -/
namespace Rule30.Copper.Minuet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape)
open Aria (rig date headSite row clock delta experiment edited observed)
variable {x y j : Nat}

private theorem value (P : Word) (p : Bool) :
    let s := Weave.start (Track.Latch.machine P).compile (p,[false])
    1058816≤2*(2*body (CTS.next s).tape+5) := by
  have e : (CTS.next (Weave.start (Track.Latch.machine P).compile (p,[false]))).tape=
      (CTS.next (Weave.start (Track.Latch.machine []).compile (p,[false]))).tape := by
    cases p <;> rfl
  dsimp only
  rw [e]
  cases p <;> decide +kernel

private theorem cost {P : Word} {s : CTS.Config (Chant.program P)} {p : Bool}
    (h : iterateSource CTS.next s j=Weave.start (Track.Latch.machine P).compile (p,[false])) :
    1058816*2^j≤age (j+1) (iterateSource CTS.next s (j+1)).tape := by
  rw [Code.plus,h,age,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 1058816]
  exact Nat.mul_le_mul_left _ (value P p)

private theorem receipt (q : Socket) (d : Nat) (u : Word) (j : Nat)
    (a : q.elapsed+age 0 u=521*2^j)
    (b : 1058816*2^j≤age (j+1) (state q.prog u (j+1)).tape) :
    Chant.due q+1<Aria.launch q d u (j+1) := by
  have w := Forte.extra q.period (Queue.Binary.elapsed q.prog u (j+1)) q.elapsed
    (Unison.bright q) (by rw [Queue.Binary.elapsed];have := Nat.two_pow_pos j;omega)
  rw [Chant.due,Chant.links,Socket.tick,Aria.launch,Refrain.instant,Nat.mul_add q.period]
  omega

theorem before (h : Ready x y j) : Chant.due (rig j x y)+1<Aria.date j x y (j+1) := by
  have a := scheduled h
  obtain ⟨p,e⟩ := h
  exact receipt (rig j x y) (delta j x y) (tape x y) j a
    (cost (P:=Verse.P) (s:=Scale.initial x y) (j:=j) (p:=p) e)

theorem site (h : Ready x y j) : headSite j x y j=Chant.port (rig j x y) := by
  have a := slot h
  have u := Aria.direct (rig j x y) (delta j x y) (tape x y)
    (by rw [a];exact launch h)
  rw [a] at u
  exact u

theorem raw (h : Ready x y j) :
    run (Aria.row j x y) (Aria.date j x y j) (headSite j x y j)=true := by
  rw [launch h,site h,Aria.supplies]
  exact decide_eq_true (active h)

theorem off (h : Ready x y j) (t : Nat) :
    ¬Watched.alarm.fires (experiment j x y t) ∧
      ∀i : Nat,experiment j x y (t+13) (0-↑i)=experiment j x y t (0-↑i) := by
  have z := (Aria.supplies j x y).trans (decide_eq_true (active h))
  rw [Aria.installed] at z
  rw [Aria.experiment,launch h,site h,Aria.installed]
  exact ⟨Aria.veto _ _ z t,Aria.unchanged _ _ z t⟩

theorem invalid (h : Ready x y j) (w : Word) :
    Refrain.accepts (clock j x y) (rig j x y).width (edited j x y) j (true::w)=false := by
  apply Refrain.veto
  change experiment j x y (Aria.date j x y j) (headSite j x y j)≠true
  rw [Aria.point,Copper.flip,if_pos rfl,raw h]
  decide

end Rule30.Copper.Minuet
