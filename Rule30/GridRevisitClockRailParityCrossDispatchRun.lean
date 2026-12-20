import Rule30.GridRevisitClockRailParityCrossDispatchStock

/-!
Scheduled zero probes in an arbitrary mixed program. The probe for
instruction k exists even when k is a decrement at zero. Only the first
k commands need to be legal.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Dispatch

def start (f : Program) (j : Nat) := source j (load f 0)
def port (f : Program) (j k : Nat) := cut j+width f 0 k
def spent (f : Program) (k : Nat) := cost f 0 k

def stateAt (f : Program) (j : Nat) : Nat → Nat
  | 0 => j
  | k+1 => (f k).act (stateAt f j k)

def frontAt (f : Program) (j : Nat) : Nat → Nat
  | 0 => head j
  | k+1 => (f k).top (frontAt f j k)

def Legal (f : Program) (j k : Nat) := ∀r,r<k → (f r).valid (stateAt f j r)
def offset (f : Program) (k : Nat) := spent f k+(f k).sense
def location (f : Program) (j k : Nat) := port f j k+(f k).ray
def limit (f : Program) (j k : Nat) := port f j (k+1)+772
def clock (f : Program) (j k : Nat) := RingScan.date (limit f j k) (offset f k)
def site (f : Program) (j k : Nat) : Int := ↑(clock f j k)-↑(location f j k)

variable {f : Program} {j k : Nat}

theorem port_next (f : Program) (j k : Nat) :
    port f j (k+1)=port f j k+(f k).width := by simp [port,width,total,Nat.add_assoc]

theorem spent_next (f : Program) (k : Nat) :
    spent f (k+1)=spent f k+(f k).cost := by simp [spent,cost,total]

theorem space (f : Program) (j k : Nat) :
    offset f k<offset f (k+1) ∧ offset f (k+1)≤limit f j k ∧
    location f j k<limit f j k ∧ location f j (k+1)<limit f j k ∧
    limit f j k<limit f j (k+1) := by
  have a := (f k).bounds
  have b : (f (k+1)).sense≤89 ∧ (f (k+1)).ray≤771 := by
    cases f (k+1) <;> simp [Instr.sense,Instr.ray]
  have c := (f (k+1)).bounds
  have e : spent f (k+1)≤port f j (k+1) := by
    have := room f 0 (k+1)
    unfold port spent;omega
  unfold offset location limit
  rw [spent_next] at e ⊢
  rw [port_next f j (k+1),port_next f j k]
  rw [port_next] at e
  omega

theorem port_large (f : Program) (j k : Nat) : 2≤port f j k :=
  Nat.le_trans (large j) (Nat.le_add_right _ _)

theorem loop (v : Legal f j k) :
    Joint (passes (start f j) (spent f k)) (port f j k)
      (frontAt f j k+1) (stateAt f j k) false ∧
    drop (passes (start f j) (spent f k)) (port f j k)=load f k := by
  induction k with
  | zero =>
    simp only [spent,cost,port,width,total,Nat.add_zero,frontAt,stateAt]
    exact installed j (load f 0)
  | succ k ih =>
    obtain ⟨h,d⟩ := ih (fun r hr => v _ (by omega))
    rw [spent_next,port_next,passes_add,frontAt,stateAt]
    exact Instr.step (port_large f j k) h (d.trans (first f k)) (v k (by omega))

theorem phase (v : Legal f j k) :
    passes (start f j) (offset f k) (location f j k)=(stateAt f j k != 0) := by
  obtain ⟨h,d⟩ := loop v
  rw [offset,passes_add]
  exact Instr.raw (port_large f j k) h (d.trans (first f k))

theorem increasing (f : Program) (j k : Nat) : clock f j k<clock f j (k+1) := by
  have a := space f j k
  have b := Nat.lt_two_pow_self (n:=limit f j k)
  have g : 2^(limit f j k)*2≤2^(limit f j (k+1)) := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold clock RingScan.date;omega

theorem probe (v : Legal f j k) :
    Rule30.run (row (start f j)) (clock f j k) (site f j k)=(stateAt f j k != 0) := by
  have a := space f j k
  have z := observe (start f j) (limit f j k) (offset f k) (location f j k)
    (by omega) a.2.2.1
  simpa only [site,clock,atTime,Cascade.frame,Int.zero_add] using z.trans (phase v)

end Dispatch

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
