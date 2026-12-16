import Rule30.TrackLyricWestRun

/-! The constant initialization works on every cyclic program whose
first command writes at least one bit and every tape beginning with a
one. In particular the same signal law is testable on small panels. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1100

theorem kickoff (p : CTS.Program) (v : Word)
    (g : 0<(Queue.production p 0 true).length) : running p (true::v) 1 := by
  let w := true::v
  let m := Queue.body (Queue.production p 0 true)
  let s := 1+8^w.length*m
  have c : Queue.cost p (3*0) true v=s := by
    simp only [Clock.cost,Clock.waitTime,Bool.not_true,Bool.false_eq_true,if_false,
      Nat.pow_zero,Nat.zero_add]
    rfl
  have a : opening p w 0 0 := .start
  have b := Clock.advance a (v:=v) (a:=true) rfl
  simp only [c,Nat.zero_add] at b
  have e : Empty.expanded p w 1 := by
    have h : 0<(HiddenTile.Ivy.Fifo.table p 0).length := g
    have x := (Empty.charged (w:=w) (u:=v) (k:=0) rfl h).2
    have z : Empty.tailAt p w 0=w.length := Nat.zero_add _
    rw [Empty.writing,z] at x
    exact x
  refine ⟨_,b,e,?_,?_⟩
  · rw [Nat.mul_div_cancel_left _ (positive p)];exact Nat.le_add_right _ _
  obtain ⟨n,h,r⟩ := learned p w
  have y := (measured b).2
  rw [Nat.mul_div_cancel_left _ (positive p)] at y ⊢
  have choice : reopen p n=s := by rw [reopen,Digits.decoded h]
  have t : 0<m := by
    unfold m
    cases u : Queue.production p 0 true with
    | nil => rw [u] at g;contradiction
    | cons d z => rw [Queue.body];omega
  have l : n<s := by
    rw [scale,Queue.body,Nat.mul_one] at h
    have := Nat.le_mul_of_pos_right (8^w.length) t
    unfold s
    omega
  exact activate h r choice l ⟨_,_,y⟩

theorem all (p : CTS.Program) (v : Word)
    (g : 0<(Queue.production p 0 true).length) :
    reports p ((Queue.code p).row (true::v)) ↔
      Halts CTS.next CTS.halted (CTS.initial p (true::v)) :=
  fromFirst (by simp) (kickoff p v g)

theorem origin (p : CTS.Program) : (Queue.panel p).source = -2 := rfl

end Rule30.TrackLyric.West.Slots
