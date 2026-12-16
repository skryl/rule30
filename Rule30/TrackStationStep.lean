import Rule30.TrackStationCycle

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

variable {P : CTS.Program} {u : Word} (h : u≠[])
variable {s : Nat} {q : State P} {c : CTS.Config P}

def Aligned (u : Word) (s : Nat) (q : State P) (c : CTS.Config P) :=
  q.phase=c.phase ∧ (q.stop=true ↔ CTS.halted c) ∧
  ∃j,q.mark=depth j ∧ epoch u+s=launch j c.tape

include h in
theorem boot (P : CTS.Program) :
    Aligned u 0 (start P) (CTS.initial P u) :=
  ⟨rfl,iff_of_false (by simp [start]) h,0,TrackRay.unit.symm,rfl⟩

include h in
theorem finish {v : Word} {j a : Nat} (e : epoch u+a=launch j v) (w : Word) :
    ∃n,Finish (place u) w a n (decide (v++w=[])) ∧ epoch u+n=launch j (v++w) := by
  by_cases l : w=[]
  · rw [l,List.append_nil]
    refine ⟨a,?_,e⟩
    rw [Finish,if_pos rfl,fresh h,empty h _ _ e]
    exact ⟨rfl,decide_eq_true_iff⟩
  refine ⟨a+2^(limit j v)*body w,?_,?_⟩
  · rw [Finish,if_neg l]
    exact ⟨arrive h e l,decide_eq_false (by simp [l])⟩
  rw [Queue.added,←Nat.add_assoc,e,Nat.add_comm]

include h in
theorem step (g : Aligned u s q c) (l : ¬CTS.halted c) :
    ∃t r,Cycle (place u) s q t r ∧ Aligned u t r (CTS.next c) := by
  have a : q.stop=false := Bool.eq_false_iff.mpr (fun e => l (g.2.1.mp e))
  obtain ⟨i,_,j,f,d⟩ := g
  cases c with
  | mk m v =>
    cases v with
    | nil => exact False.elim (l rfl)
    | cons b v =>
      change q.phase=m at i
      subst m
      change epoch u+s=launch j (b::v) at d
      obtain ⟨x,z⟩ := selected h d
      let w := if b then P.rules q.phase else []
      obtain ⟨n,u,e⟩ := finish h z w
      let r : State P := ⟨turn (P:=P) q.phase,depth (j+3),decide (v++w=[])⟩
      rw [advancePhase]
      rw [←f] at x
      exact ⟨n,r,⟨a,rfl,_,b,_,x,u⟩,rfl,decide_eq_true_iff,j+3,rfl,e⟩

end Rule30.TrackStation
