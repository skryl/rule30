import Rule30.CompassBellApertureSevenSoundPortEscortDrain

/-! Local launch and earlier storage interventions are separate tests.
At launch the clock itself turns cleanly when the tip is flipped.
At every earlier storage date a one-cell change suffices to veto the
guarded delivery, even if the subsequent stock is no longer intact. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Tide (pivot spot)
open ForwardLoom.Glass (change)

variable {x : Row} {q : Int} {c : Clock} {i n t : Nat}

theorem Strip.copy (h : Strip x q) : Strip (change x q) q := by
  refine ⟨?_,?_⟩
  · intro i l
    rw [change,if_neg (by omega)]
    exact h.guard i l
  intro i l
  rw [change,if_neg (by omega)]
  exact h.lower i l

theorem Strip.flip (h : Strip x q) (a : Heard x q) :
    let y := change x q
    (∀s≤129,run y s (q-57)=run x s (q-57)) ∧
    (∀s≤130,run y s (q-57)=Canal.clock (12+s)) ∧
    (∀s≤129,¬Canal.hit (run y s) (q-57)) ∧ ¬Heard y q := by
  have z : change x q q=true := by simp [change,necessary a]
  have r := h.copy
  refine ⟨?_,?_,?_,fun b=>Bool.false_ne_true ((necessary b).symm.trans z)⟩
  · intro s l
    rw [r.start.1 _ l,h.start.1 _ l]
  · intro s l
    by_cases u : s≤129
    · exact r.start.1 s u
    rw [show s=130 by omega,r.due.2,z];decide
  intro s l
  rcases Nat.lt_or_eq_of_le l with g|rfl
  · exact r.start.2.1 s g
  rw [Canal.hit,r.due.1,z]
  simp

theorem veto (a : Heard (run c.x (c.P*n)) (spot c i n)) (l : t≤c.P*n) :
    ¬Heard (run (Chorus.edited c (5*i) t) (c.P*n-t)) (spot c i n) := by
  intro h
  have r := Chorus.altered (c:=c) (i:=5*i) l
  rw [Tide.Source.agrees] at r
  exact r.1 ((necessary h).trans (necessary a).symm)

/-- Direct consequences on the receiving pair of any real delivery. -/
structure Crossing (x : Row) (q : Int) : Prop where
  stock : Strip x q
  emitted : Packet.Has x (q-16+1) 16 0xadb
  arrives : Canal.First x (q-57) 129
  renewed : Packet.Has (run x 129) (q-57+1) 16 0xadb
  initial : ∀s≤129,run x s (q-57)=Canal.clock (12+s)
  breaks : run x 130 (q-57)≠Canal.clock (12+130)
  clear : ∀s≤130,run (change x q) s (q-57)=Canal.clock (12+s)
  preserved : ∀s≤129,¬Canal.hit (run (change x q) s) (q-57)

theorem send (h : Strip x q) (a : Heard x q) : Crossing x q := by
  have l := necessary a
  obtain ⟨f,z⟩ := h.first l
  obtain ⟨_,d,g,_⟩ := h.flip a
  exact ⟨h,h.guard.live l,f,h.packet l,h.start.1,z,d,g⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
