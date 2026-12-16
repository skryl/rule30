import Rule30.CompassBellApertureSevenSoundPortRivetFree
import Rule30.WatchHeadCanalMeterThirteenVerdict

/-! An alternative preparation for the same Boolean test as
Rivet Free. Two eastern cells on the ordinary Canal supply
the answer to a singleton command three ticks later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def read (x : Row) := Free.check (x 2) (x 4)
def sense (a c b : Bool) := a || (!c && !b)

structure Ready (x : Row) : Prop where
  lower : Lower x 0 8
  front : x 1=false
  guard : x 3=true → x 2=true

structure Fresh (x : Row) : Prop extends Ready x where
  active : x 2=true → x 3=true ∨ x 4=true

variable {x : Row}

theorem reach (h : Lower x 0 8) (q : x 1=false) : trace x 0 8 3 := by
  have a : ¬hit x 0 := fun u=>Bool.false_ne_true (q.symm.trans u.2)
  have m := h.next a
  have b : ¬hit (Rule30.step x) 0 :=
    fun u=>Bool.false_ne_true (u.1.symm.trans m.current)
  have n := m.next b
  have z : Rule30.step (Rule30.step x) 1=false := by
    change localRule (Rule30.step x 0)
      (localRule (x 0) (x 1) (x 2)) (localRule (x 1) (x 2) (x 3))=false
    rw [m.current,h.current,q]
    cases x 2 <;> cases x 3 <;> decide
  have c : ¬hit (Rule30.step (Rule30.step x)) 0 :=
    fun u=>Bool.false_ne_true (z.symm.trans u.2)
  refine ⟨?_,n.next c⟩
  intro i l
  have s : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases s with rfl|rfl|rfl
  · exact ⟨h,a⟩
  · exact ⟨m,b⟩
  exact ⟨n,c⟩

theorem logic (h : Lower x 0 8) (q : x 1=false) :
    run x 3 1=sense (x 2) (x 3) (x 4) := by
  obtain ⟨m,_⟩ := (reach h q).1 1 (by decide)
  obtain ⟨n,_⟩ := (reach h q).1 2 (by decide)
  change localRule (run x 2 0)
    (localRule (run x 1 0) (localRule (x 0) (x 1) (x 2)) (localRule (x 1) (x 2) (x 3)))
    (localRule (localRule (x 0) (x 1) (x 2)) (localRule (x 1) (x 2) (x 3))
      (localRule (x 2) (x 3) (x 4)))=_
  rw [m.current,n.current,h.current,q]
  cases x 2 <;> cases x 3 <;> cases x 4 <;> decide

theorem Ready.output (h : Ready x) : run x 3 1=read x := by
  rw [logic h.lower h.front,read]
  have e := h.guard
  cases a : x 2 <;> cases c : x 3 <;> cases b : x 4 <;>
    simp [a,b,c,sense,Free.check] at e ⊢

theorem Ready.issue (h : Ready x) : hit (run x 3) 0 ↔ read x=true := by
  rw [hit,(reach h.lower h.front).2.current,show (0:Int)+1=1 by decide,h.output]
  exact and_iff_right rfl

theorem Ready.survivor (h : Ready x) (q : read x=false) :
    x 2=false ∧ x 3=false ∧ x 4=true := by
  simp [read,Free.check] at q
  exact ⟨q.1,Bool.eq_false_iff.mpr (fun v=>Bool.false_ne_true (q.1.symm.trans (h.guard v))),q.2⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
