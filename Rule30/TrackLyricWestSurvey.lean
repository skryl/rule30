import Rule30.TrackLyricWestTransition
import Rule30.TrackLyricWestBoot

/-! A first scan reads only the input, ignoring writes. Its first
empty report supplies the raw tape length. The next appointment is
the true return of the first command. No input-dependent date has
to be installed in the receiver. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1100

variable {p : CTS.Program} {w v : Word} {q k : Nat}

theorem survey (h : q+(Queue.body w+1)=scale k v)
    (r : start p (trace p w) q false) :
    ∃n,n+(Queue.body w+1)=scale (k+v.length) [] ∧ start p (trace p w) n false := by
  induction v generalizing q k with
  | nil => exact ⟨q,h,r⟩
  | cons a v ih =>
    let n := q+Queue.skip (3*k) a
    have next : n+(Queue.body w+1)=scale (k+1) v := by
      rw [show n=q+Queue.skip (3*k) a by rfl,Nat.add_right_comm,h,←launch,←launch,
        Queue.pop,Nat.mul_succ]
    have choice : increment p q false a=n := by rw [increment,Digits.decoded h];rfl
    have l : q<n := Nat.lt_add_of_pos_right (Queue.positive _ _)
    have y := cross h r choice l ⟨_,_,next⟩
    rw [List.length_cons,show k+(v.length+1)=k+1+v.length by omega]
    exact ih next y

theorem learned (p : CTS.Program) (w : Word) :
    ∃n,n+(Queue.body w+1)=scale w.length [] ∧ start p (trace p w) n false := by
  have r : start p (trace p w) 0 false := first _ _
  have h : 0+(Queue.body w+1)=scale 0 w := by simp [scale]
  have y := survey h r
  rw [Nat.zero_add] at y
  exact y

theorem primed (P v : Word) :
    let p := Shape.table P
    let w := true::v
    start p (trace p w) (Clock.boot p w.length/period p) true := by
  let p := Shape.table P
  let w := true::v
  obtain ⟨n,h,r⟩ := learned p w
  have y := (measured (Clock.start P v).1).2
  change start p (trace p w) (Clock.boot p w.length/period p) true
  have choice : reopen p n=Clock.boot p w.length/period p := by
    rw [reopen,Clock.initialBody,Digits.decoded h,Clock.boot,Nat.mul_div_cancel_left _ (positive _)]
  have l : n<Clock.boot p w.length/period p := by
    rw [←choice,reopen,Clock.initialBody,Digits.decoded h]
    rw [scale,Queue.body,Nat.mul_one] at h
    omega
  exact activate h r choice l ⟨_,_,y⟩

end Rule30.TrackLyric.West.Slots
