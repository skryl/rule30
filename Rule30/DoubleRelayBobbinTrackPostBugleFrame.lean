import Rule30.DoubleRelayBobbinTrackPostBugleReturn

/-! Glue Beacon tests across frame boundaries, including a full
eastward return and the 482 ticks until the next launch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (Blank Frame found)

structure Clip (x : Row) (n : Nat) (b : Bool) (s : Nat) : Prop where
  blank : Blank x
  exact : ∀dense t,t<n → (found true dense x t ↔ b=true ∧ t=s)

variable {x y : Row} {i : Nibble} {b : Bool} {n m k s : Nat}

theorem ordinary (g : Armed x (issue k y) i) (l : k≤15) :
    Frame true x (Apex.period k) i :=
  Beacon.normal (r:=reader) (y:=Apex.supply (carry k y)) g
    (by change k≤100;omega)

theorem homeward (g : Armed x (back k y) i) (l : k≤15) :
    Frame true x (Apex.period k+2082) i := by
  apply Beacon.standard (r:=reader) (n:=Apex.distance k+160) (y:=Apex.supply (carry k y)) g
  · unfold Apex.distance;omega
  · unfold Apex.period Apex.distance;omega
  simp [Beacon.distanceMax,Apex.period,Apex.distance]
  omega

theorem clip (u : Frame true x n i) (h : Blank (run x n)) (v : i=5 ↔ b=true) :
    Clip x n b 2109 :=
  ⟨u.blank,fun dense t l => by rw [u.exact h dense l,v]⟩

theorem earlier (u : Frame true x n i) (h : Clip (run x n) m b s) (v : i≠5) :
    Clip x (n+m) b (n+s) := by
  refine ⟨u.blank,?_⟩
  intro dense t l
  by_cases a : t<n
  · rw [u.exact h.blank dense a]
    simp [v,show t≠n+s by omega]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n≤t by omega)
  rw [Beacon.shift,h.exact _ _ (by omega)]
  simp

theorem now (u : Frame true x n i) (h : Clip (run x n) m false s) (v : i=5 ↔ b=true) :
    Clip x (n+m) b 2109 := by
  refine ⟨u.blank,?_⟩
  intro dense t l
  by_cases a : t<n
  · rw [u.exact h.blank dense a,v]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n≤t by omega)
  rw [Beacon.shift,h.exact _ _ (by omega)]
  simp [show n+j≠2109 by have := u.length;omega]

theorem waits (g : Armed x (wait k y) (pending b)) {v : Bool}
    (h : Clip (run x (17982*k)) n v s) :
    Clip x (17982*k+n) v (17982*k+s) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    exact h
  | succ k ih =>
    rw [wait] at g
    have w : turn 15 (pending b)=pending b := by cases b <;> decide +kernel
    have e := returned g
    rw [w] at e
    rw [Nat.mul_succ,Nat.add_comm,run_add] at h
    rw [Nat.mul_succ,Nat.add_comm (17982*k) 17982,Nat.add_assoc,Nat.add_assoc]
    exact earlier (ordinary g (by decide)) (ih e h) (by cases b <;> decide +kernel)

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
