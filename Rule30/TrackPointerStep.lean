import Rule30.TrackPointerRelease

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

variable {P : CTS.Program} {u : Word} (h : u≠[])
variable {s : Nat} {q : State P} {c : CTS.Config P}

include h in
theorem cycle (g : Valid u s q c) (l : ¬CTS.halted c) :
    ∃t r,Cycle (reading u) s q t r ∧ Valid u t r (CTS.next c) := by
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
      obtain ⟨n,o,settled,next,z'⟩ := resume h d (P.rules q.phase)
      let m' : State P := ⟨turn (P:=P) q.phase,front u (j+3),decide (v++r=[])⟩
      rw [advancePhase]
      refine ⟨n,m',⟨a,rfl,_,_,?_,?_,w.symm,?_⟩,rfl,decide_eq_true_iff,
        j+3,o,rfl,next,?_⟩
      · rw [f];exact times u j y z e
      · intro v
        rw [x];exact ((early h d).mp v).1
      · rw [TrackNeedle.update,x];exact settled
      rw [Nat.pow_add,show (2:Nat)^3=8 by decide]
      have := Nat.two_pow_pos j
      split at z' <;> omega

end Rule30.TrackPointer
