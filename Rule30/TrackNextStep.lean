import Rule30.TrackNextPop

namespace Rule30.TrackNext
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackCable (Line Ready Timer Arrival UnitState Aligned Boot Regular divide atSite)

variable {P : CTS.Program} {start k : Nat} {p : Wire} {L : Line}
variable {s a n m : Nat} {w : Word} {b y : Bool} {q r v : UnitState P}

def Cycle (start k : Nat) (p : Wire) (s : Nat) (q : UnitState P) (n : Nat) (r : UnitState P) :=
  q.stop=false ∧ r.phase=turn (P:=P) q.phase ∧
    ∃b d,Pop p q.line s b d ∧ r.line=divide q.line d ∧
      Ready start (k+1) p r.line d (if b then P.rules q.phase else []) n r.stop

theorem Cycle.unique (g : Cycle start k p s q n r) (h : Cycle start k p s q m v) :
    n=m ∧ r=v := by
  obtain ⟨_,x,b,t,f,i,o⟩ := g
  obtain ⟨_,u,c,z,l,j,y⟩ := h
  obtain ⟨rfl,rfl⟩ := f.unique l
  rw [i] at o;rw [j] at y
  obtain ⟨z,d⟩ := o.unique y
  refine ⟨z,?_⟩
  cases r;cases v
  simp only at x u i j d
  congr <;> first | exact x.trans u.symm | exact i.trans j.symm | exact d

variable {P : CTS.Program} {u : Word} (h : u≠[])
variable {s k start : Nat} {q : UnitState P} {c : CTS.Config P}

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
      obtain ⟨n,l,e,x⟩ := TrackCable.ready (start:=start) (k:=k+1) h p y w
      let r : UnitState P := ⟨turn (P:=P) q.phase,divide q.line t,decide (v++w=[])⟩
      rw [advancePhase]
      refine ⟨n,r,⟨a,rfl,b,t,f,rfl,(ready h).mpr l⟩,rfl,decide_eq_true_iff,?_⟩
      rw [Nat.mul_succ]
      exact ⟨e,p.later x⟩

end Rule30.TrackNext
