import Rule30.Quad.GliderEchoLine

/-! The first deviation on the outgoing track. The selector bit seen
there by a local observer also enters the speed-changing transfer. -/
namespace Rule30.Quad.Glider.Echo
open Ruler (frame add)
open Packet Choice

def launchTime (i : Nat) := 4228+7134*i
def launchSite (i : Nat) : Int := -1273-2132*↑i
def port (i : Nat) := site 0 i-5506
def launch (x : Row) (i : Nat) := run x (launchTime i) (launchSite i)

theorem turn (m : Nat) (b : Bool) (i : Nat) (e : i≤m) :
    Read (frame (seed m b) (7134*i+2114)) (bus 0 i)
      (b && (i==m)) true false (drop (route m b) (i+1)) := by
  have h := (start m b).read i
  rw [arrival,command,show elapsed m b i=i by simp [elapsed,Nat.min_eq_right e],
    show 7088*i+46*i=7134*i by omega] at h
  have g : decide (m<i+1)=(i==m) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq]
    omega
  rwa [g] at h

theorem selector (m : Nat) (b : Bool) (i : Nat) (e : i≤m) :
    launch (seed m b) i = (!(b && (i==m))) := by
  have h := (turn m b i e).write.2.2.2.2
  rw [←add,Table.pick] at h
  rw [launch,show launchTime i=7134*i+2114+2114 by unfold launchTime;omega,
    show launchSite i=bus 0 i-2748+↑(7134*i+2114+2114) by unfold launchSite bus site;omega]
  exact h.trans (by cases (b && (i==m)) <;> decide)

theorem deviation (m : Nat) (b : Bool) :
    (∀ i<m,launch (seed m b) i=true) ∧ launch (seed m b) m=(!b) := by
  constructor
  · intro i e
    rw [selector _ _ _ (Nat.le_of_lt e)]
    simp [Nat.ne_of_lt e]
  rw [selector _ _ _ (Nat.le_refl _)]
  simp

theorem send (m : Nat) (b : Bool) :
    Send (frame (seed m b) (launchTime m)) (port m) (!b) wire := by
  have g := (turn m b m (Nat.le_refl _)).stage.2
  rw [←add,later,show 7134*m+2114+2114=launchTime m by unfold launchTime;omega,
    show bus 0 m-2753=port m by unfold bus port;omega,
    show Table.pick true false (b && (m==m))=(!b) by cases b <;> simp [Table.pick]] at g
  exact g

theorem release_bit (m : Nat) :
    port m+5+↑(launchTime m)=launchSite m := by
  unfold port site launchTime launchSite
  omega

/-- The same ray contains a stored one before the write. A local command
selects one of the two cells and supplies the transfer with its complement. -/
theorem write (m : Nat) (b : Bool) :
    let x := frame (seed m b) (7134*m+2114)
    x (bus 0 m+5)=b ∧ x (bus 0 m-65)=true ∧ x (bus 0 m-18)=false ∧
    x (port m+5)=true ∧ frame x 2114 (port m+5)=(!b) := by
  have g := (turn m b m (Nat.le_refl _)).write
  rw [show port m+5=bus 0 m-2748 by unfold port bus;omega]
  simpa [Table.pick] using g

theorem quiet_forever (m i : Nat) : launch (seed m false) i=true := by
  rw [show seed m false=seed i false by funext k;rw [seed,seed,passive,passive]]
  exact (deviation i false).2

end Rule30.Quad.Glider.Echo
