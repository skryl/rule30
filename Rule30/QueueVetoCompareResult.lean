import Rule30.QueueVetoCompareVeto

/-! Reusable criterion including a sufficient arithmetic test for
the response to fit inside the matching nonempty append. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)
open Watched (alarm)
open Repetition (Failed)

theorem result :
    (alarm.eventually b.row ↔ b.good=true) ∧
    (Failed (run b.row) 0 ↔ b.good=true) ∧
    (b.good=true → Watched.Control.First b.row b.due) ∧
    (b.good=false → ∀t, ¬alarm.fires (run b.row t)) ∧
    (∀t, ¬alarm.fires (b.veto t)) :=
  ⟨b.decision,b.heartbeat,b.report,b.never,b.suppressed⟩

namespace Matches
variable {b} {w : Word} (g : b.Matches w)
include g

theorem interval :
    commandAt w b.index=b.tick w ∧ b.tick w<b.opening ∧
    b.opening<b.visit ∧ b.visit<b.trigger := by
  refine ⟨g.launch,g.follow,?_,?_⟩
  · have := b.bounds.1
    unfold visit opening;omega
  have := b.timing.1
  unfold trigger;omega

theorem inTime (q : b.good=true)
    (l : (b.tape w).length=b.width)
    (a : b.size+2*b.k+2≤body (b.tape w))
    (m : 0<body (Queue.Binary.emit program b.index true)) :
    b.trigger+72<commandAt w (b.index+1) := by
  obtain ⟨u,e⟩ := g.front
  rw [q] at e
  rw [e,List.length_cons] at l
  have p : b.index+1+u.length=b.index+b.width := by omega
  have y : 74<b.unit := by
    have h : rate≤b.unit := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [Bobbin.rateEq] at h;omega
  have h : b.trigger+72<b.unit*(2*body (b.tape w)+5+1+2*b.size) := by
    have z := Nat.mul_le_mul_left b.unit
      (show 1+4*(b.size+1+b.k)+4+1≤2*body (b.tape w)+5+1+2*b.size by omega)
    rw [Nat.mul_add _ _ 1,Nat.mul_add _ _ 4,Nat.mul_one] at z
    rw [trigger,land,release,b.duration.2]
    omega
  rw [g.cost e,Queue.Binary.cost,p,Nat.pow_add,Queue.Binary.pop,
    if_pos (show true=true from rfl),Nat.mul_one,tick,moment,age,
    Nat.mul_add rate (2^b.index),←Nat.mul_assoc rate (2^b.index),
    ←Nat.mul_assoc rate (_*2),←Nat.mul_assoc rate (_*_),←Nat.mul_assoc rate (2^b.index)]
  apply Nat.lt_of_lt_of_le h
  change b.unit*_≤b.unit*_+(b.unit+b.unit*b.size*2*_)
  rw [Nat.mul_add b.unit _ (2*b.size),Nat.mul_add b.unit _ 1,Nat.mul_one,
    Nat.mul_comm 2 b.size,←Nat.mul_assoc b.unit b.size]
  have v := Nat.le_mul_of_pos_right (b.unit*b.size*2) m
  omega

end Matches
end Board
end Rule30.QueueVeto.Compare
