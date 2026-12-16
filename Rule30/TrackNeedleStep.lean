import Rule30.TrackNeedleRelease

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {P : CTS.Program} {u : Word} (h : u≠[])
variable {s : Nat} {q : State P} {c : CTS.Config P}

def Init (P : CTS.Program) (p : Nat → Int) : State P :=
  ⟨⟨0,P.positive⟩,p 0,false⟩

def Valid (u : Word) (s : Nat) (q : State P) (c : CTS.Config P) :=
  q.phase=c.phase ∧ (q.stop=true ↔ CTS.halted c) ∧
  ∃j t,q.mark=front u j ∧ epoch u+t=launch j c.tape ∧ t≤s ∧ s<t+2^j

include h in
theorem initial (P : CTS.Program) :
    Valid u 0 (Init P (reading u)) (CTS.initial P u) := by
  refine ⟨rfl,iff_of_false (by simp [Init]) h,0,0,?_,rfl,Nat.le_refl _,by decide⟩
  change index (epoch u+0)-anchor u=front u 0
  rw [Nat.add_zero,epoch,indexed];rfl

theorem advancePhase {i : Fin P.size} {b : Bool} {v : Word} :
    CTS.next (⟨i,b::v⟩ : CTS.Config P)=
      ⟨turn (P:=P) i,v++(if b then P.rules i else [])⟩ := by
  cases b <;> simp [CTS.next,turn]

include h in
theorem advance (g : Valid u s q c) (l : ¬CTS.halted c) :
    ∃t r,Move (reading u) s q t r ∧ Valid u t r (CTS.next c) := by
  have a : q.stop=false := Bool.eq_false_iff.mpr (fun e => l (g.2.1.mp e))
  obtain ⟨i,_,j,t,f,d,y,z⟩ := g
  cases c with
  | mk m v =>
    cases v with
    | nil => exact False.elim (l rfl)
    | cons b v =>
      change q.phase=m at i
      subst m
      change epoch u+t=launch j (b::v) at d
      have e := (Queue.aligned j (b::v))
      rw [←d] at e
      obtain ⟨x,w,_⟩ := measured d
      let r := if b then P.rules q.phase else []
      obtain ⟨n,o,settled,next,p,bnd⟩ := release h d (P.rules q.phase)
      let m' : State P := ⟨turn (P:=P) q.phase,front u (j+3),decide (v++r=[])⟩
      rw [advancePhase]
      refine ⟨n,m',⟨a,rfl,_,_,?_,w.symm,?_⟩,rfl,decide_eq_true_iff,
        j+3,o,rfl,next,p,bnd⟩
      · rw [f];exact times u j y z e
      rw [update,x]
      exact settled

end Rule30.TrackNeedle
