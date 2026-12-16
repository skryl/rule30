import Rule30.TrackStackCycle

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

def Boot (P : CTS.Program) (n : Nat) : UnitState P :=
  ⟨⟨0,P.positive⟩,fun _ => True,n⟩

def Aligned {P : CTS.Program} (u : Word) (k s : Nat) (q : UnitState P)
    (c : CTS.Config P) :=
  q.phase=c.phase ∧ q.slots=c.tape.length ∧
    epoch u+s=launch (3*k) c.tape ∧ Regular q.line u (3*k) s

variable {P : CTS.Program} {u : Word} (h : u≠[])
variable {s k : Nat} {q : UnitState P} {c : CTS.Config P}

theorem init (u : Word) (P : CTS.Program) :
    Aligned u 0 0 (Boot P u.length) (CTS.initial P u) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro t e;simp [Boot]

theorem empty (g : Aligned u k s q c) :
    q.slots=0 ↔ CTS.halted c := by
  rw [g.2.1,List.length_eq_zero_iff];rfl

include h in
theorem step (g : Aligned u k s q c) (l : ¬CTS.halted c) :
    ∃t r,Cycle (tape u) s q t r ∧ Aligned u (k+1) t r (CTS.next c) := by
  have a : 0<q.slots := Nat.pos_of_ne_zero (fun x => l ((empty g).mp x))
  obtain ⟨i,m,d,z⟩ := g
  cases c with
  | mk phase v =>
    cases v with
    | nil => exact False.elim (l rfl)
    | cons b v =>
      change q.phase=phase at i
      subst phase
      change q.slots=(b::v).length at m
      have slots : q.slots-1=v.length := by rw [m,List.length_cons];omega
      change epoch u+s=launch (3*k) (b::v) at d
      obtain ⟨c,f,_,y,p⟩ := selected h z (by omega) d
      let w := if b then P.rules q.phase else []
      let t := c+2^(limit (3*k+3) v)*body w
      have e : epoch u+t=launch (3*k+3) (v++w) := by
        unfold t;rw [Queue.added,←Nat.add_assoc,y,Nat.add_comm]
      let r : UnitState P := ⟨turn (P:=P) q.phase,divide q.line c,(v++w).length⟩
      rw [advancePhase]
      refine ⟨t,r,⟨a,rfl,b,c,f,rfl,?_,?_⟩,rfl,rfl,?_⟩
      · rw [slots];exact (complete p (by omega) y).mpr e
      · rw [slots];exact List.length_append
      rw [Nat.mul_succ]
      exact ⟨e,p.later (Nat.le_add_right _ _)⟩

end Rule30.TrackStack
