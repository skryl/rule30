import Rule30.CopperPianoMotion

/-! On a genuine singleton, one diagnostic flip of the launch cell suppresses the report for all time. The edited row agrees everywhere with an independently initialized comparison orbit. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable (q : Socket) (u : Word)

/-- Counterfactual after a single edit to the actual command head. -/
def change := Aria.change (board q u) (q.time u q.command) (atSite q u q.command)

/-- A second ordinary startup for testing the cable. -/
def companion := Quartet.synthetic (age 0 u+2^(q.command+1))

theorem exchange :
    flip (run (Chant.board q u) q.tick) (Chant.port q)=
      run (Chant.board q (companion q u)) q.tick := by
  apply Chant.exchange
  apply Quartet.decodedAge <;> rw [age,Nat.pow_zero,Nat.one_mul,Nat.pow_succ] <;> omega

theorem difference :
    flip (run (board q u) q.tick) (port q)=run (board q (companion q u)) q.tick := by
  funext i
  rw [flip,translateBy,translateBy,←exchange,flip,←position]
  simp only [Int.add_right_inj]

variable {q u}

theorem mute (a : Ready q u) (t : Nat) :
    ¬Watched.alarm.fires (run (board q (companion q u)) t) := by
  apply silent (reserve a)
  rw [←exchange,flip,if_pos rfl,front a]
  rfl

theorem directTime (a : Ready q u) (g : live q.prog u q.command)
    (e : (state q.prog u q.command).tape=Aria.singleton) :
    q.time u q.command=q.tick := by
  have h := cost q u g
  rw [e,Aria.weight] at h
  unfold Ready at a
  exact congrArg (q.period*·) (show q.strobe u q.command=q.elapsed by omega)

theorem veto (a : Ready q u) (h : q.time u q.command=q.tick) (t : Nat) :
    ¬Watched.alarm.fires (change q u t) := by
  rw [change,Aria.change,direct q u h,h]
  split
  · rename_i l
    exact (report a).2 t (by unfold due;omega)
  rename_i l
  rw [difference,←run_add,Nat.add_sub_of_le (Nat.le_of_not_gt l)]
  exact mute a t

end Rule30.Copper.Piano
