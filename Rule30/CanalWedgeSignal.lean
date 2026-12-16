import Rule30.CanalWedgeGate
import Rule30.CouplerClock

namespace Rule30.Coupler.Wedge
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! Exactly one rejected word, and an unbounded series of return
links under either outcome. -/
open Repetition
variable {x : Row} {r : Int} (n : Nat)

theorem excluded (x : Row) (r : Int) :
    input x r=false ↔ x (r+33)=false ∧ x (r+34)=false ∧
      x (r+35)=false ∧ x (r+36)=true := by
  simp [input,accept,and_assoc]

theorem Ready.report (h : Ready x r) (g : input x r=true) :
    First x (r-41*↑n) (85+129*n) ∧ Pulse (run x (85+129*n)) (r-41*↑n) ∧
      Broken (run x) (r-41*↑n) (85+129*n+1) := by
  obtain ⟨c,d⟩ := h.fire g
  obtain ⟨a,b⟩ := deliver c d n
  exact ⟨a,b,Coupler.missing (Coupler.downstream h.1 n) a b (by omega) (by omega)⟩

theorem Ready.heard (h : Ready x r) :
    Failed (run x) (r-41*↑n) ↔ input x r=true := by
  refine ⟨?_,fun g => (h.report n g).2.2.fails⟩
  intro f
  cases a : input x r with
  | true => rfl
  | false =>
    obtain ⟨t,k⟩ := f
    have e := (h.lock a).1 n
    have z (u : Nat) := (Coupler.rhythm (Coupler.downstream h.1 n) u (fun j _ => e j)).current
    exfalso
    apply k
    rw [z,z,clock,clock,show (4+n+(t+13))%13=(4+n+t)%13 by omega]

def distance (x : Row) (r : Int) :=
  (x (r+33)).toNat+(!x (r+34)).toNat+(!x (r+35)).toNat+(x (r+36)).toNat

theorem Ready.mark (h : Ready x r) (e : distance x r≤2) :
    First x (r-41*↑n) (85+129*n) ∧ Broken (run x) (r-41*↑n) (85+129*n+1) := by
  have a : input x r=true := by
    apply Bool.ne_false_iff.mp
    intro g
    obtain ⟨u,v,w,y⟩ := (excluded x r).mp g
    rw [distance,u,v,w,y] at e
    exact (by decide : ¬(3:Nat)≤2) e
  exact ⟨(h.report n a).1,(h.report n a).2.2⟩

end Rule30.Coupler.Wedge
