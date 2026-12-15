import Rule30.WatchHeadCanalFerryTransit

/-! With no terminal coupling, the register and its entire
western half-line recur forever. No eastern boundary conditions
are needed, even at the intermediate four-tick contacts. -/
namespace Rule30.Cable.Ferry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

def Held (x : Row) (m : Int) := Below x (medium m) m

variable {x z : Row} {m : Int} {k : Nat}

theorem Held.step (h : Held x m) (q : Fresh x z m) :
    Held (run z 7) (m-3) ∧ run z 7 (m-3)=x m := by
  have r : Ready x m (0+1) := fun i _ l => h i l
  obtain ⟨a,b⟩ := r.recovers q
  refine ⟨?_,b⟩
  intro i l
  by_cases e : i<m-11
  · rw [q.west i e,←lower m i e]
    exact (Sluice.ordinary x m 11).west (x:=medium m) h 11 (by decide) i (by omega)
  exact a i (by omega) l

theorem Transit.forever (q : Transit x m k z) (h : Held x m) :
    Held z (m-3*↑k) ∧ z (m-3*↑k)=x m := by
  induction q with
  | @stop x z m e =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨fun i l => (e i (by omega)).trans (h i l),e m (by omega)⟩
  | @go x u v z m k e f q ih =>
    have a : Held u m := fun i l => (e i (by omega)).trans (h i l)
    obtain ⟨b,c⟩ := a.step f
    obtain ⟨p,r⟩ := ih b
    rw [show m-3*↑(k+1:Nat)=m-3-3*↑k by omega]
    exact ⟨p,r.trans (c.trans (e m (by omega)))⟩

theorem Held.forever (h : Held x m) (k : Nat) :
    Held (run x (11*k)) (m-3*↑k) ∧ run x (11*k) (m-3*↑k)=x m :=
  (natural x m k).forever h

end Rule30.Cable.Ferry
