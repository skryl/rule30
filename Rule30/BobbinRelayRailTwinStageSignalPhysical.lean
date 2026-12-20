import Rule30.BobbinRelayRailTwinStageSignalCycle

/-!
The unedited signal and a one-cell diagnostic on the same schedule.
Overriding this contact selects the entire next count, and fixes the
complement at the next contact. The return dates grow exponentially.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 5000000

theorem space (k j r : Nat) :
    spent k j r+1+cost k j≤room k j r ∧ port k j r<room k j r ∧
    port k j (r+1)<room k j r ∧ room k j r<room k j (r+1) := by
  have l : cost k j<span k j := by
    have := Zero.Cycle.bound k j
    unfold cost span;omega
  have u := Nat.mul_le_mul_right r (Nat.le_of_lt l)
  unfold room spent port
  rw [Nat.mul_succ (span k j) (r+1),Nat.mul_succ]
  omega

theorem signal (a b : Bool) (k j r : Nat) :
    Rule30.run (row (initial a b k j)) (clock k j r) (site k j r)=
      (Zero.Cycle.count b k r != 0) := by
  obtain ⟨h,d⟩ := loop a b k j r
  have f := (tap h (d.trans (expose a k j))).1
  have t := space k j r
  have z := observe (initial a b k j) (room k j r) (spent k j r+1) (port k j r)
    (by omega) t.2.1
  rw [passes_add] at z
  simpa only [site,clock,atTime,Cascade.frame,Int.zero_add] using z.trans f

theorem selected (a b v : Bool) (k j r : Nat) :
    let x := passes (initial a b k j) (spent k j r+1)
    let y := replace x (port k j r) v
    At (passes y (Zero.cost k j)) (port k j (r+1)) (Short.line (choose v k)) ∧
    drop (passes y (Zero.cost k j)) (port k j (r+1))=material a k j := by
  obtain ⟨h,d⟩ := loop a b k j r
  have f := returned h (d.trans (expose a k j)) v
  rw [show port k j (r+1)=port k j r+span k j by unfold port;rw [Nat.mul_succ];omega,
    passes_add]
  exact f

theorem causal (a b v : Bool) (k j r : Nat) (p : 0<k) :
    clock k j r<clock k j (r+1) ∧
    Rule30.run (Rec.trial (row (initial a b k j)) (clock k j r) (site k j r) v)
      (clock k j (r+1)-clock k j r) (site k j (r+1))=(!v) := by
  obtain ⟨h,d⟩ := selected a b v k j r
  have f := (tap h (d.trans (expose a k j))).1
  rw [show (choose v k != 0)=(!v) by
    cases v
    · exact bne_iff_ne.mpr (Nat.ne_of_gt p)
    · rfl] at f
  have z := space k j r
  have q := Flip.Reset.transfer (initial a b k j) v (p:=port k j r) z.1 z.2.2.2 z.2.2.1
  have e : spent k j (r+1)+1=spent k j r+1+cost k j := by
    unfold spent;rw [Nat.mul_succ];omega
  change scan (passes _ (Zero.cost k j)) (port k j (r+1))=(!v) at f
  have u := q.2
  rw [show cost k j=Zero.cost k j+1 by unfold cost;omega,passes_add _ (Zero.cost k j)] at u
  unfold site clock
  rw [e]
  refine ⟨q.1,?_⟩
  rw [show cost k j=Zero.cost k j+1 by unfold cost;omega]
  exact u.trans f

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
