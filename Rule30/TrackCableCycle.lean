import Rule30.TrackCableTimer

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

def Ready (start k : Nat) (p : Wire) (L : Line) (a : Nat) (w : Word) (n : Nat) (b : Bool) :=
  if w=[] then n=a ∧ b=(p a).fresh
  else Timer start k p L a w n ∧ b=false

structure UnitState (P : CTS.Program) where
  phase : Fin P.size
  line : Line
  stop : Bool

variable {P : CTS.Program} {start k : Nat} {p : Wire} {L : Line}
variable {s a n m : Nat} {w : Word} {b y : Bool} {q r v : UnitState P}

def Cycle (start k : Nat) (p : Wire) (s : Nat) (q : UnitState P) (n : Nat) (r : UnitState P) :=
  q.stop=false ∧ r.phase=turn (P:=P) q.phase ∧
    ∃b d,Pop p q.line s b d ∧ r.line=divide q.line d ∧
      Ready start (k+1) p r.line d (if b then P.rules q.phase else []) n r.stop

theorem Ready.unique (g : Ready start k p L a w n b) (h : Ready start k p L a w m y) :
    n=m ∧ b=y := by
  unfold Ready at g h
  split at g <;> rename_i e
  · rw [if_pos e] at h
    exact ⟨g.1.trans h.1.symm,g.2.trans h.2.symm⟩
  rw [if_neg e] at h
  exact ⟨g.1.unique h.1,g.2.trans h.2.symm⟩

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

end Rule30.TrackCable
