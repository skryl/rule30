import Rule30.TrackHeartbeatUnique
import Rule30.TrackHeartbeatSignal

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! On any of the shared installations with an edge, an
unbounded set of forever-incrementing controls fail even if
the receiver is allowed to break its rhythm near an arbitrary
sparse command schedule, including on live runs. -/

open Copper.GuardForever (away start never)
open DoubleRelay.Bobbin

variable {x : Row} {a b z : Int}

theorem aligned {A B : Nat} (d : Center.Edge x z)
    (h : Carries (frame x A) a) (g : Carries (frame x B) b) :
    a+↑A=b+↑B := Carries.unique d h.absolute g.absolute

theorem offClock (h : ¬Carries x a) {f : Nat → Nat} (m : Ordered f) (r : Sparse f)
    {p : Nat} (hp : 0<p) (W T : Nat) :
    ∃t,T≤t ∧ run x (t+p) a≠run x t a ∧ ¬Near f t W := by
  apply Classical.byContradiction
  intro v
  apply h
  exact ⟨f,p,W,T,m,r,hp,fun t l e => Classical.byContradiction fun j => v ⟨t,l,e,j⟩⟩

theorem Family.HasEdge.live {L : Family} (d : L.HasEdge) (i : Int) (n : Nat) :
    ∃m,n≤m ∧ ¬Halts (Two.step away) (Two.stopped away) (start m) ∧
        ¬Carries (L.row away (start m)) i := by
  obtain ⟨z,f⟩ := d
  by_cases h : Carries (L.row away (start n)) i
  · let m := L.age away (start n)+1
    refine ⟨m,Nat.le_succ_of_le (L.grows n),never m,?_⟩
    intro y
    rw [L.same] at h y
    have u := aligned f h y
    have := L.grows m
    unfold m at *
    omega
  exact ⟨n,Nat.le_refl _,never n,h⟩

theorem outside {f : Nat → Nat} (d : Center.Edge x z)
    (l : a<b) (m : Ordered f) (r : Sparse f) {p q : Nat} (hp : 0<p) (hq : 0<q)
    (W T : Nat) :
    ∃t,T≤t ∧ (run x (t+p) a≠run x t a ∨ run x (t+q) b≠run x t b) ∧ ¬Near f t W := by
  by_cases c : Carries x a
  · obtain ⟨t,u,v,n⟩ := offClock (fun h => twoClocks d l c h) m r hq W T
    exact ⟨t,u,.inr v,n⟩
  obtain ⟨t,u,v,n⟩ := offClock c m r hp W T
  exact ⟨t,u,.inl v,n⟩

end Rule30.TrackHeartbeat
