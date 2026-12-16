import Rule30.CompassBellApertureSevenSoundPortRivetReefVerdict

/-! Counterfactual changes at the physical input. Either tested
cell of any quiet contact can activate the queue release. Every
fresh active contact has a one-cell veto at that verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def probe (x : Row) (i : Int) := Sentry.flip x i

variable {x : Row} {i : Int}

theorem during (h : Ready x) (l : 2≤i) :
    Lower (probe x i) 0 8 ∧ probe x i 1=false := by
  refine ⟨fun k=>?_,?_⟩
  · rw [probe,Sentry.flip,Tower.trial,if_neg (by omega),h.lower]
  rw [probe,Sentry.flip,Tower.trial,if_neg (by omega),h.front]

theorem quietEdit (h : Ready x) (q : read x=false) (a : i=2 ∨ i=4) :
    Ready (probe x i) ∧ Loss (probe x i) 0 ∧ Meter.Thirteen.tape (run (probe x i) 23)=[] := by
  obtain ⟨p,r,s⟩ := h.survivor q
  obtain ⟨l,m⟩ := during h (show 2≤i by omega)
  have k : Ready (probe x i) := ⟨l,m,fun e=>by
    rw [probe,Sentry.flip,Tower.trial,if_neg (by omega),r] at e;cases e⟩
  have u : read (probe x i)=true := by
    rcases a with rfl|rfl <;> simp [read,probe,Sentry.flip,Tower.trial,Free.check,p,s]
  exact ⟨k,k.loss ⟨fun j v=>by omega,u⟩,k.empty.mpr u⟩

theorem Fresh.veto (h : Fresh x) (q : read x=true) :
    ∃i : Int,(i=2 ∨ i=4) ∧ trace (probe x i) 0 8 3 ∧
      run (probe x i) 3 1=false ∧ Rhythm (run (probe x i) 4) 4 := by
  obtain ⟨i,a,b⟩ : ∃i : Int,(i=2 ∨ i=4) ∧
      sense (probe x i 2) (probe x i 3) (probe x i 4)=false := by
    cases u : x 2 with
    | true =>
      refine ⟨2,.inl rfl,?_⟩
      rcases h.active u with e|e <;> simp [sense,probe,Sentry.flip,Tower.trial,e,u]
    | false =>
      simp [read,Free.check,u] at q
      exact ⟨4,.inr rfl,by simp [sense,probe,Sentry.flip,Tower.trial,u,q]⟩
  obtain ⟨p,r⟩ := during h.toReady (show 2≤i by omega)
  have g := reach p r
  have v := (logic p r).trans b
  exact ⟨i,a,g,v,shape (g.2.next (fun u=>Bool.false_ne_true (v.symm.trans u.2)))⟩

theorem Fresh.edit (h : Fresh x) :
    (read x=false → ∀i : Int,i=2 ∨ i=4 → Loss (probe x i) 0) ∧
    (read x=true → ∃i : Int,(i=2 ∨ i=4) ∧ run (probe x i) 3 1=false ∧
      Rhythm (run (probe x i) 4) 4) := by
  refine ⟨fun q _ g=>(quietEdit h.toReady q g).2.1,fun q=>?_⟩
  obtain ⟨i,a,_,e,v⟩ := h.veto q
  exact ⟨i,a,e,v⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
