import Rule30.TrackFrontSignalPhase
import Rule30.CouplerWicketVeto

namespace Rule30.TrackFront.Signal
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Coupler.Wicket (Ready Low FirstLow before hold mask)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 700000

/-! Both raw temporal words work from tick zero. No phase, time
limit or knowledge of the number of previous visits is needed. -/

variable {x : Row} {a i : Int} {k t : Nat}

theorem clear (h : Ready x a) (g : ∀j,¬Low x a j) (t : Nat) :
    ¬code x a t ∧ ¬shortCode x a t := by
  have p := phases h (k:=t) (t:=t) (fun j _ => g j) (by omega)
  exact ⟨p.1 (by omega),p.2⟩

theorem signal (h : Ready x a) (b : x (a+3)=true) (g : ∃j,Low x a j) :
    ∃k,FirstLow x a (k+1) ∧ code x a (11*k+4) ∧ shortCode x a (11*k+6) := by
  obtain ⟨k,f⟩ := Coupler.Wicket.firstLow g
  cases k with
  | zero => exact False.elim (Bool.false_ne_true ((show x (a+3)=false from f.1).symm.trans b))
  | succ k =>
    have e := early h f
    exact ⟨k,f,e.1,e.2.2.1⟩

theorem longIff (h : Ready x a) (b : x (a+3)=true) :
    (∃t,code x a t) ↔ ∃k,Low x a k := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro u
    exact (clear h (fun j v => u ⟨j,v⟩) t).1 g
  intro g
  obtain ⟨k,_,f,_⟩ := signal h b g
  exact ⟨_,f⟩

theorem shortIff (h : Ready x a) (b : x (a+3)=true) :
    (∃t,shortCode x a t) ↔ ∃k,Low x a k := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro u
    exact (clear h (fun j v => u ⟨j,v⟩) t).2 g
  intro g
  obtain ⟨k,_,_,f⟩ := signal h b g
  exact ⟨_,f⟩

theorem receiver (h : Ready x a) (b : x (a+3)=true) (d : i+14≤a) :
    ((∃t,code x a t) ↔ Reports x i) ∧ ((∃t,shortCode x a t) ↔ Reports x i) := by
  rw [longIff h b,shortIff h b,Coupler.Wicket.occurs h d]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackFront.Signal
