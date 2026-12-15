import Rule30.WatchHeadCanalSyncInput

/-! All phase-one tests through the first success. On a rejection
the actual command begins at the same tick as the physical test.
The detector is monitored on every intervening tick too. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)
open Edge (detector)
open Age.Writes (prog goal prior)

variable {w : Word} {j : Nat}

theorem live (h : Grid.ready w j) (l : j<w.length) :
    Age.Run prog (sender w) 0 (2*j+1) (strobe w.length j) := by
  obtain ⟨b,v,_,e⟩ := opening h l
  have p : (sender w).E+0=launch 0 (prior j++b::v) := by rw [←e];rfl
  have q := Edge.route (loaded w) p
  rw [←e,Queue.limit,width,Age.Writes.width,Nat.zero_add,Nat.zero_add,
    show 3*(2*w.length)=6*w.length by omega,elapsed] at q
  exact q

theorem state (h : Grid.ready w j) (l : j<w.length) :
    (sender w).State (iterateSource CTS.next (source w) (2*j+1)) (strobe w.length j) :=
  (live h l).endState ((sender w).start (w:=input w) rfl)

theorem activeMove (h : Grid.ready w j) (l : j<w.length) :
    let a := sender w
    let u := strobe w.length j
    ∃ d, a.RawMove (Fast.shape prog) (a.row u) d ∧ 0<d ∧
      a.State (iterateSource CTS.next (source w) (2*j+2)) (u+d) := by
  intro a u
  obtain ⟨g,p⟩ := a.rawTransition (loaded w) (state h l)
  have active : ¬CTS.halted (iterateSource CTS.next (source w) (2*j+1)) := by
    intro q
    have v := (trace h l).2.1
    rw [show (iterateSource CTS.next (source w) (2*j+1)).tape=[] from q,
      List.getElem?_eq_getElem l] at v
    contradiction
  obtain ⟨d,f⟩ := g.mpr active
  have n := Latch.Scan.add prog (source w) (2*j+1) 1
  rw [show 2*j+2=2*j+1+1 by omega,n,iterateSource,iterateSource]
  exact ⟨d,f,p d f⟩

theorem mark (h : Grid.ready w j) (l : j<w.length) :
    let a := sender w
    let u := strobe w.length j
    a.Mark 2 1 (a.row u) ↔ detector.fires (run a.x (a.P*u)) := by
  intro a u
  exact (a.mark (p:=goal) (state h l)).symm.trans ((now h l).trans (request h).symm)

theorem inspected (h : Grid.ready w j) (l : j<w.length) :
    let a := sender w
    let u := strobe w.length j
    let k := 2*j+1
    Age.Run prog a 0 k u ∧ Age.Writes.count (source w) k=j+1 ∧
    (∀ i<k, ¬goal.marked (iterateSource CTS.next (source w) i)) ∧
    (∀ t<a.P*u, ¬detector.fires (run a.x t)) ∧
    a.row u (-↑(a.P*u:Nat))=(!w[j]) ∧
    (detector.fires (run a.x (a.P*u)) ↔ w[j]=true) ∧
    (a.Mark 2 1 (a.row u) ↔ detector.fires (run a.x (a.P*u))) := by
  intro a u k
  obtain ⟨_,_,q,p⟩ := trace h l
  have r := sample h
  have s := request h
  rw [List.getElem?_eq_getElem l] at r s
  rw [Option.some.injEq] at s
  refine ⟨live h l,q,p,earlier h,?_,s,mark h l⟩
  rw [Fast.Clock.row,Ruler.frame,show (-↑(a.P*u:Nat):Int)+↑(a.P*u:Nat)=0 by omega]
  exact r

theorem first (h : Grid.First w j) :
    let a := sender w
    let u := strobe w.length j
    let k := 2*j+1
    Age.Run prog a 0 k u ∧ Age.Writes.count (source w) k=j+1 ∧
    (∀ i<k, ¬goal.marked (iterateSource CTS.next (source w) i)) ∧
    (∀ t<a.P*u, ¬detector.fires (run a.x t)) ∧ a.Mark 2 1 (a.row u) ∧
    detector.fires (run a.x (a.P*u)) := by
  obtain ⟨g,q,p,e,_,_,m⟩ := inspected (Grid.readyAt h) h.hit.2
  exact ⟨g,q,p,e,m.mpr (active h),active h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
