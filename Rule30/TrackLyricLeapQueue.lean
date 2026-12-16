import Rule30.TrackLyricLeap
import Rule30.PentaTollEastStrikeGridFifoAppend

/-! Arbitrarily long FIFO words. The path does not use their length,
contents, control state or history. At each raw tick the listener
accepts exactly one high bit. -/
namespace Rule30.TrackLyric.Leap
open Penta.Toll.East.StrikeGrid.Fifo
set_option Elab.async false
set_option maxHeartbeats 950000

def row (p : List Bool) := (Append.install p).row []

theorem blank (p : List Bool) : clear (row p) 8 := by
  intro j l
  rw [row,Append.east _ _ _ l]
  simp

theorem pulse (p : List Bool) (t : Nat) :
    run (row p) t (site t)=true ↔ ∃k,t=524288*k+69556 ∧ Append.queue p k=[] := by
  rw [pin (blank p)]
  apply exists_congr
  intro k
  rw [←run_add,row,(Append.readings _ _ _).1,Append.empty]

theorem train (p : List Bool) (t : Nat) :
    run (row p) t (site t)=true ↔
      p.any id=false ∧ ∃n : Nat,t=524288*(p.length+n)+69556 := by
  rw [pulse]
  simp only [←Append.empty,Append.report,decide_eq_true_eq]
  constructor
  · rintro ⟨k,h,a,l⟩
    exact ⟨a,k-p.length,by omega⟩
  rintro ⟨a,n,h⟩
  exact ⟨p.length+n,h,a,by omega⟩

theorem wait (p : List Bool) (a : p.any id=false) (cut : Nat)
    (h : 524288*p.length≤cut) :
    ∃t,cut≤t ∧ t<cut+524288 ∧ run (row p) t (site t)=true := by
  let j := (cut+454731)/524288
  exact ⟨524288*j+69556,by unfold j;omega,by unfold j;omega,
    (train _ _).mpr ⟨a,j-p.length,by unfold j;omega⟩⟩

theorem anytime (p : List Bool) (cut : Nat) :
    (∃t,cut≤t ∧ run (row p) t (site t)=true) ↔ ∃k,Append.queue p k=[] := by
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨k,_,z⟩ := (pulse p t).mp h
    exact ⟨k,z⟩
  rintro ⟨k,h⟩
  rw [←Append.empty,Append.report,decide_eq_true_eq] at h
  obtain ⟨t,l,_,a⟩ := wait _ h.1 (cut+524288*p.length) (by omega)
  exact ⟨t,by omega,a⟩

theorem silent (p : List Bool) (a : p.any id=true) (t : Nat) :
    run (row p) t (site t)=false := by
  exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (((train p t).mp h).1.symm.trans a)

theorem consecutive (p : List Bool) (t : Nat) (h : run (row p) t (site t)=true) :
    run (row p) (t+524288) (site (t+524288))=true ∧
      ∀d : Nat,0<d → d<524288 → run (row p) (t+d) (site (t+d))=false := by
  obtain ⟨a,n,rfl⟩ := (train p t).mp h
  refine ⟨(train p _).mpr ⟨a,n+1,by omega⟩,?_⟩
  intro d l u
  apply Bool.eq_false_iff.mpr
  intro z
  obtain ⟨_,k,e⟩ := (train p _).mp z
  omega

end Rule30.TrackLyric.Leap
