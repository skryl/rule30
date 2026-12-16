import Rule30.CompassBellApertureSevenSoundPortRivetReefStore

/-! There is no choice of contact time at run time. Every live
contact consumes both input cells on the pre-existing orbit.
The condition on the first four cells is restored by each pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def row (x : Row) (j : Nat) := run x (13*j)
def Held (x : Row) (j : Nat) := ∀k<j,read (row x k)=false
def Trigger (x : Row) (j : Nat) := Held x j ∧ read (row x j)=true

structure Loss (x : Row) (j : Nat) : Prop where
  before : ∀t<13*j+4, Rhythm (run x t) t
  first : ∀t<13*j,warn (run x t)=false
  request : warn (row x j)=true
  arrival : Canal.First x 0 (13*j+3)
  marker : gate (run x (13*j+4))=true
  low : run x (13*j+4) 0=false
  fires : Sound.alarmBit.fires (run x (13*j+4))
  release : Meter.Thirteen.Released (run x 3) j

variable {x : Row} {t j : Nat}

theorem Ready.renew (h : Ready x) (v : Held x j) :
    trace x 0 8 (13*j) ∧ Ready (row x j) := by
  induction j with
  | zero => exact ⟨⟨fun i l=>by omega,h.lower⟩,h⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := ih (fun k l=>v k (by omega))
    obtain ⟨e,f⟩ := b.next (v j (by omega))
    rw [row,Nat.mul_succ,run_add]
    refine ⟨⟨?_,?_⟩,f.toReady⟩
    · intro i l
      by_cases g : i<13*j
      · exact a.1 i g
      obtain ⟨r,rfl⟩ : ∃r:Nat,i=13*j+r := ⟨i-13*j,by omega⟩
      rw [run_add]
      obtain ⟨m,n⟩ := e.1 r (by omega)
      exact ⟨m.phase (by omega),n⟩
    rw [run_add]
    exact e.2.phase (by omega)

theorem Ready.fresh (h : Ready x) (v : Held x (j+1)) : Fresh (row x (j+1)) := by
  rw [row,Nat.mul_succ,run_add]
  exact ((h.renew (j:=j) (fun k l=>v k (by omega))).2.next (v j (by omega))).2

theorem Ready.intact (h : Ready x) (v : Held x j) : trace x 0 8 (13*j+3) := by
  obtain ⟨d,r⟩ := h.renew v
  have e := reach r.lower r.front
  refine ⟨?_,?_⟩
  · intro i l
    by_cases g : i<13*j
    · exact d.1 i g
    obtain ⟨k,rfl⟩ : ∃k:Nat,i=13*j+k := ⟨i-13*j,by omega⟩
    rw [run_add]
    obtain ⟨m,n⟩ := e.1 k (by omega)
    exact ⟨m.phase (by omega),n⟩
  rw [run_add]
  exact e.2.phase (by omega)

theorem Ready.rhythm (h : Ready x) (v : Held x j) (l : t<13*j+4) :
    Rhythm (run x t) t := by
  have q := h.intact v
  by_cases a : t<13*j+3
  · exact shape (q.1 t a).1
  rw [show t=13*j+3 by omega]
  exact shape q.2

theorem Ready.earlyWarn (h : Ready x) (v : Held x j) (l : t<13*j) :
    warn (run x t)=false := by
  rw [warn,(h.rhythm v (by omega)).enter]
  by_cases m : t%13=0
  · have e := v (t/13) (by omega)
    rw [row,show 13*(t/13)=t by omega] at e
    rw [e,Bool.and_false]
  rw [decide_eq_false m,Bool.false_and]

theorem Ready.loss (h : Ready x) (v : Trigger x j) : Loss x j := by
  have a := (h.renew v.1).2
  have b := h.intact v.1
  have c : Canal.First x 0 (13*j+3) := by
    refine ⟨?_,fun i l=>(b.1 _ l).2⟩
    rw [run_add]
    exact a.issue.mpr v.2
  have d : Canal.First (run x 3) 0 (13*j) := by
    refine ⟨?_,?_⟩
    · rw [←run_add,Nat.add_comm];exact c.1
    intro i l
    rw [←run_add]
    exact c.2 _ (by omega)
  obtain ⟨k,e,g⟩ := h.admit.released d
  have m := a.report
  rw [row,←run_add] at m
  refine ⟨fun _ l=>h.rhythm v.1 l,fun _ l=>h.earlyWarn v.1 l,?_,c,m.marker,
    m.out.trans (by rw [show read (run x (13*j))=true from v.2];rfl),m.alarm.mpr v.2,?_⟩
  · rw [warn,a.marked,v.2];rfl
  rw [show j=k by omega]
  exact g

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
