import Rule30.CopperOctaveSchedule

/-! The receiver tests the same command during the two actual executions. Even the report is earlier than the end of the alternative 36-bit write or entry to the singleton orbit. -/
namespace Rule30.Copper.Octave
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
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable {h : Nat} (z : Fill h)

theorem time0 (b : Bool) :
    (rig z).time (tape z b) (K h)=(rig z).period*first z b :=
  congrArg ((rig z).period * ·) (elapsed0 z b)

theorem time1 (b : Bool) :
    (rig z).time (tape z b) (K h+1)=(rig z).period*nextAt z b :=
  congrArg ((rig z).period * ·) (elapsed1 z b)

theorem interval (b : Bool) :
    first z b≤delay z ∧ delay z<nextAt z b := by
  have a := effective z
  have c := big h
  have d := narrow z false
  have e := narrow z true
  obtain ⟨i,j,_⟩ := place h
  rw [Nat.pow_succ,←show span h=2^K h from rfl] at j
  unfold baseAge begin at i j
  simp only [Bool.false_eq_true,if_false] at i j
  cases b <;> simp only [first,begin,nextAt,finish,Bool.false_eq_true,if_false,if_true] <;> omega

theorem inside (b : Bool) :
    let q := rig z
    q.time (tape z b) (K h)≤q.tick ∧ q.tick<q.time (tape z b) (K h+1) := by
  dsimp only
  rw [time0,time1,Socket.tick,duration]
  exact ⟨Nat.mul_le_mul_left _ (interval z b).1,
    Nat.mul_lt_mul_of_pos_left (interval z b).2 (Unison.bright _)⟩

theorem due :
    (rig z).due=130*(rig z).tick+201 := by
  have y : (rig z).budget=0 := rfl
  rw [Socket.due,Socket.links,Socket.allowance,y,Nat.mul_zero]
  omega

theorem markInside :
    (rig z).due<(rig z).time (tape z true) (K h+1) := by
  rw [due,Socket.tick,duration,time1]
  let r := (rig z).period
  have e : 0<r := Unison.bright _
  have a := (interval z false).2
  have l := narrow z true
  have b : 130*delay z+202≤nextAt z true := by
    have c := big h
    simp only [nextAt,finish,Bool.false_eq_true,if_false,if_true] at a ⊢
    omega
  have f := Nat.mul_le_mul_left r b
  rw [Nat.mul_add,Nat.mul_left_comm _ 130] at f
  unfold r at *
  omega

theorem advance :
    (rig z).due<(rig z).time (tape z false) (preludeCount h+200) := by
  let L := span h
  have m : L*2^91=2^(preludeCount h+200) := by
    unfold L span K
    rw [←Nat.pow_add]
  let w := (now z false (preludeCount h+200)).tape
  have t : L*2^91≤age (preludeCount h+200) w := by
    rw [m,age]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have f : nextAt z true≤Queue.Binary.elapsed p (tape z false) (preludeCount h+200) := by
    change nextAt z true≤age (preludeCount h+200) w-age 0 (tape z false)
    have g := narrow z false
    have c := big h
    rw [show (2:Nat)^91=2475880078570760549798248448 by decide] at t
    unfold L at *
    simp only [nextAt,finish,if_true]
    omega
  have k := markInside z
  rw [time1] at k
  exact Nat.lt_of_lt_of_le k (Nat.mul_le_mul_left _ f)

end Rule30.Copper.Octave
