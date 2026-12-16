import Rule30.CyclicScanTripGate

/-! Three adjacent live cells show 110, 011 or 000. The former two
regenerate a full pulse exactly one lap apart. The last enters a closed
quiet set with the whole eastern half-line unrestricted. -/
namespace Rule30.CyclicScan.Trip
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update)
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def send (z : Bits) := if z.1 then quiet else if z.2 then early else late

variable {x : Row} {b : Int} {z : Bits} {n s : Nat}

theorem Face.lower (h : Face x b z) : Lower x b 1 := by
  intro i
  rw [h.below _ (by omega),west,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.lower]

theorem Face.rails (h : Face x b z) :
    x (b+22)=(!z.1 && z.2) ∧ x (b+23)=(!z.1) ∧ x (b+24)=(!z.1 && !z.2) := by
  have c : 3≤width z := by rcases z with ⟨i,j⟩;cases i <;> cases j <;> decide
  obtain ⟨a,d,f⟩ := show x (b+22)=(word z).testBit 0 ∧ x (b+23)=(word z).testBit 1 ∧
      x (b+24)=(word z).testBit 2 from by
    rw [show b+23=b+22+↑(1:Nat) by omega,show b+24=b+22+↑(2:Nat) by omega]
    exact ⟨by simpa using (h.above 0 (by omega)).symm,(h.above 1 (by omega)).symm,(h.above 2 (by omega)).symm⟩
  rw [a,d,f]
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> decide

theorem Face.holds (h : Face x b z) : (send z).holds x b := by
  have f : Packet.Has x (b+1) 21 base := by
    intro i l
    rw [h.below _ (by omega),west,Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.upper]
  have g : Packet.Has x (b+1+↑(21:Nat)) (width z) (word z) := by
    rw [show b+1+↑(21:Nat)=b+22 by omega]
    exact h.above
  have a : ∃u∈(send z).free,(send z).width=21+width z ∧
      (send z).val u=Plan.Packed.join 1 21 base (word z) := by
    rcases z with ⟨i,j⟩
    cases i <;> cases j <;> decide
  obtain ⟨u,l,s,w⟩ := a
  exact ⟨u,l,by rw [s,w];exact f.append g⟩

theorem Face.lock (h : Face x b z) (l : z.1=true) : Off x b := by
  have p := h.holds
  rw [send,if_pos l] at p
  exact (Coupler.closed h.lower p quiet_checked).1

theorem Face.packet (h : Face x b z) (l : z.1=false) :
    Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.trace x b 1 (Tempo.delay z.2) ∧
      Pulse (run x (Tempo.delay z.2)) b := by
  have p := h.holds
  rw [send,if_neg (by simp [l])] at p
  cases w : z.2
  · rw [w,if_neg (by decide : ¬false=true)] at p
    have g := verified h.lower p late_checked
    exact ⟨g.1,g.1.2.phase (by decide),g.2⟩
  rw [w,if_pos rfl] at p
  have g := verified h.lower p early_checked
  exact ⟨g.1,g.1.2.phase (by decide),g.2⟩

theorem Face.route (h : Face (run x s) (Tempo.station n) z) (r : Tempo.Room s n) :
    Tempo.Delivery (run x) s n z.1 z.2 :=
  Tempo.delivery r h.lower h.packet h.lock

end Rule30.CyclicScan.Trip
