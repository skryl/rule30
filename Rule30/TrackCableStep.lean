import Rule30.TrackCableCycle

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)
open TrackPointer (Meet Visit Repeat trips)

variable {P : CTS.Program} {u : Word} (h : u≠[])
variable {s k start : Nat} {q : UnitState P} {c : CTS.Config P}

def Boot (P : CTS.Program) : UnitState P := ⟨⟨0,P.positive⟩,fun _ => True,false⟩

def Aligned (u : Word) (k s : Nat) (q : UnitState P) (c : CTS.Config P) :=
  q.phase=c.phase ∧ (q.stop=true ↔ CTS.halted c) ∧
    epoch u+s=launch (3*k) c.tape ∧ Regular q.line u (3*k) s

include h in
theorem init (P : CTS.Program) : Aligned u 0 0 (Boot P) (CTS.initial P u) := by
  refine ⟨rfl,iff_of_false (by simp [Boot]) h,rfl,?_⟩
  intro t e;simp [Boot]

include h in
theorem ready {v : Word} {L : Line} {j a : Nat} (g : Regular L u j a)
    (e : epoch u+a=launch j v) (w : Word) :
    ∃n,Ready start k (code u) L a w n (decide (v++w=[])) ∧
      epoch u+n=launch j (v++w) ∧ a≤n := by
  by_cases l : w=[]
  · rw [l,List.append_nil]
    refine ⟨a,?_,e,Nat.le_refl _⟩
    rw [Ready,if_pos rfl]
    exact ⟨rfl,Bool.eq_iff_iff.mpr
      ((decide_eq_true_iff).trans ((pulse h).trans (empty h _ _ e)).symm)⟩
  refine ⟨a+2^(limit j v)*body w,?_,?_,Nat.le_add_right _ _⟩
  · rw [Ready,if_neg l]
    exact ⟨delay h g e l,decide_eq_false (by simp [l])⟩
  rw [Queue.added,←Nat.add_assoc,e,Nat.add_comm]

include h in
theorem step (g : Aligned u k s q c) (l : ¬CTS.halted c) :
    ∃n r,Cycle start k (code u) s q n r ∧ Aligned u (k+1) n r (CTS.next c) := by
  have a : q.stop=false := Bool.eq_false_iff.mpr (fun e => l (g.2.1.mp e))
  obtain ⟨i,_,d,z⟩ := g
  cases c with
  | mk m v =>
    cases v with
    | nil => exact False.elim (l rfl)
    | cons b v =>
      change q.phase=m at i
      subst m
      change epoch u+s=launch (3*k) (b::v) at d
      obtain ⟨t,f,_,y,p⟩ := selected h z (by omega) d
      let w := if b then P.rules q.phase else []
      obtain ⟨n,l,e,x⟩ := ready (start:=start) (k:=k+1) h p y w
      let r : UnitState P := ⟨turn (P:=P) q.phase,divide q.line t,decide (v++w=[])⟩
      rw [advancePhase]
      refine ⟨n,r,⟨a,rfl,b,t,f,rfl,l⟩,rfl,decide_eq_true_iff,?_⟩
      rw [Nat.mul_succ]
      exact ⟨e,p.later x⟩

end Rule30.TrackCable
