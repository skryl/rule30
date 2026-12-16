import Rule30.TrackStationTimer

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)

def Finish (B : Board) (w : Word) (a n : Nat) (z : Bool) :=
  if w=[] then n=a ∧ (z=true ↔ Fresh B a)
  else Delay B w a n ∧ z=false

variable {B : Board} {w : Word} {a n m : Nat} {b y : Bool}

theorem Finish.unique (g : Finish B w a n b) (h : Finish B w a m y) : n=m ∧ b=y := by
  unfold Finish at g h
  split at g <;> rename_i e
  · rw [if_pos e] at h
    exact ⟨g.1.trans h.1.symm,by cases b <;> cases y <;> simp_all⟩
  rw [if_neg e] at h
  exact ⟨g.1.unique h.1,g.2.trans h.2.symm⟩

structure State (P : CTS.Program) where
  phase : Fin P.size
  mark : Nat
  stop : Bool

variable {P : CTS.Program} {s : Nat} {q r v : State P}

def start (P : CTS.Program) : State P := ⟨⟨0,P.positive⟩,1,false⟩

def Cycle (B : Board) (s : Nat) (q : State P) (n : Nat) (r : State P) :=
  q.stop=false ∧ r.phase=turn (P:=P) q.phase ∧
  ∃a b t,Choose B s q.mark a b t r.mark ∧
    Finish B (if b then P.rules q.phase else []) t n r.stop

theorem Cycle.unique (g : Cycle B s q n r) (h : Cycle B s q m v) :
    n=m ∧ r=v := by
  obtain ⟨_,x,a,b,t,p,d⟩ := g
  obtain ⟨_,u,c,f,z,l,j⟩ := h
  obtain ⟨rfl,rfl,rfl,e⟩ := p.unique l
  obtain ⟨i,k⟩ := d.unique j
  refine ⟨i,?_⟩
  cases r;cases v
  simp only at x u e k
  congr <;> first | exact x.trans u.symm | exact e | exact k

end Rule30.TrackStation
