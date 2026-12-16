import Rule30.TrackHeartbeatBlank

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Unboundedly many permanently running inputs cause
arbitrarily late disagreements for every positive period. -/

open Copper.GuardForever (away start never)
open DoubleRelay.Bobbin

def Unsettled (x : Row) (i : Int) :=
  ∀ p, 0<p → ∀ N, ∃ t,N≤t ∧ run x (t+p) i≠run x t i

theorem unsettled {x : Row} {i : Int} (h : ¬Settles x i) : Unsettled x i := by
  intro p hp N
  apply Classical.byContradiction
  intro e
  exact h ⟨p,N,hp,fun t ht => Classical.byContradiction fun ne => e ⟨t,ht,ne⟩⟩

variable {L : Family}

theorem Family.HasEdge.late (d : L.HasEdge) (i : Int) (n : Nat) :
    ∃m, n≤m ∧ ¬Halts (Two.step away) (Two.stopped away) (start m) ∧
        Unsettled (L.row away (start m)) i := by
  obtain ⟨z,f⟩ := d
  by_cases h : Settles (L.row away (start n)) i
  · let m := L.age away (start n)+1
    have u : n≤m := Nat.le_succ_of_le (L.grows n)
    refine ⟨m,u,never m,unsettled ?_⟩
    intro g
    rw [L.same] at h g
    have y := only f h g
    have := L.grows m
    unfold m at *
    omega
  exact ⟨n,Nat.le_refl _,never n,unsettled h⟩

theorem Family.HasEdge.falseAlarm (d : L.HasEdge) (i : Int) {p : Nat} (hp : 0<p) :
    ¬L.solves (breakAt i p) := by
  intro h
  obtain ⟨m,_,e,f⟩ := d.late i 0
  obtain ⟨t,g,n⟩ := f p hp 0
  exact e ((h _ _).mp ((broken i p _).mpr (fun u => n (u t g))))

theorem six (i : Int) {p : Nat} (hp : 0<p) :
    ¬fixedQueue.solves (breakAt i p) ∧ ¬twinQueue.solves (breakAt i p) ∧
    ¬fixedSpan.solves (breakAt i p) ∧ ¬twinSpan.solves (breakAt i p) ∧
    ¬fixedQuiet.solves (breakAt i p) ∧ ¬twinQuiet.solves (breakAt i p) :=
  ⟨fixedQueueEdge.falseAlarm i hp, twinQueueEdge.falseAlarm i hp,
   fixedSpanEdge.falseAlarm i hp, twinSpanEdge.falseAlarm i hp,
   fixedQuietEdge.falseAlarm i hp, twinQuietEdge.falseAlarm i hp⟩

end Rule30.TrackHeartbeat
