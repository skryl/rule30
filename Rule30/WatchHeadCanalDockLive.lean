import Rule30.WatchHeadCanalDockBoard

/-! Every reached command places its actual Queue tap at the
stationary detector. The active duration is selected only after
the placement. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)
open Age.Writes (prog goal)

def Inspection (s : Deck) (n : Nat) (w : Word) (j : Nat) :=
  let a := s.sender n w
  let u := strobe n w.length j
  let t := a.P*u
  let k := 2*j+1
  let r := a.tap (address j)
  let b := (w[j]?).getD false
  let z := iterateSource CTS.next (source n w) k
  (s.code n).row (input n w)=a.x ∧
  a.Loaded prog ∧ Age.Run prog a 0 k u ∧
  Age.Writes.count (source n w) k=1 ∧
  (∀ i<k, ¬goal.marked (iterateSource CTS.next (source n w) i)) ∧
  a.State z u ∧ z.phase=goal.mark ∧ z.tape.head?=some b ∧
  (∃ d, a.RawMove (Fast.shape prog) (a.row u) d ∧ 0<d ∧ a.State (CTS.next z) (u+d)) ∧
  r+↑t=0 ∧ a.row u r=(!b) ∧
  (∀ t'<t, ¬detector.fires (run a.x t')) ∧
  (a.Mark 2 1 (a.row u) ↔ b=true) ∧
  (detector.fires (run a.x t) ↔ a.Mark 2 1 (a.row u)) ∧
  (∀ v, detector.fires (trial (run a.x t) (r+↑t) v) ↔ v=false)

variable {s : Deck} (n : Nat) {w : Word} {j : Nat}

theorem inspect (k : Covered s w.length) (h : Grid.ready w j) (l : j<w.length) :
    Inspection s n w j := by
  let a := s.sender n w
  let u := strobe n w.length j
  have f : a.Loaded prog := (s.build n w).loaded _
  have g : a.E=launch 0 (input n w) := rfl
  obtain ⟨p,q,r,t⟩ := history n h l
  obtain ⟨m,c⟩ := active f g h l
  have v := s.tuned n w k h l
  have e : a.P*u=time n w.length+offset j := aligned _ _ _
  obtain ⟨y,z⟩ := v.live (k j l) a rfl rfl u e
  unfold Inspection
  rw [List.getElem?_eq_getElem l]
  refine ⟨s.placed n w,f,live f g h l,r,t,state f g h l,p,?_,c,y,z,?_,m,?_,?_⟩
  · exact q.trans (List.getElem?_eq_getElem l)
  · intro t' l'
    exact v.before t' (Nat.lt_of_lt_of_eq l' e)
  · change detector.fires (run (s.board n w) (a.P*u)) ↔ _
    rw [e]
    exact (v.detect (k j l)).trans m.symm
  intro b
  change detector.fires (trial (run a.x (a.P*u)) (a.tap (address j)+↑(a.P*u)) b) ↔ _
  rw [y,e]
  exact v.edit (k j l) b

theorem first (k : Covered s w.length) (h : Grid.First w j) :
    let x := s.sender n w
    let u := strobe n w.length j
    Inspection s n w j ∧ x.Mark 2 1 (x.row u) ∧ detector.fires (run x.x (x.P*u)) := by
  intro x u
  have p := inspect n k (Grid.readyAt h) h.hit.2
  refine ⟨p,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,r,q,_⟩ := p
  have m := r.mpr (by rw [h.hit.1];rfl)
  exact ⟨m,q.mpr m⟩

theorem silent (h : true∉w) (t : Nat) :
    ¬detector.fires (run ((s.code n).row (input n w)) t) := by
  rw [s.placed,s.same n w h]
  exact s.quiet _ _

theorem sourceAlarm (k : Covered s w.length) :
    detector.eventually ((s.code n).row (input n w)) ↔
      Halts CTS.next goal.marked (source n w) := by
  change _ ↔ marked n w
  rw [answer]
  constructor
  · rintro ⟨t,g⟩
    exact Classical.byContradiction fun e => silent n e _ g
  intro h
  obtain ⟨j,r⟩ := (Grid.occurs w).mp h
  rw [s.placed]
  exact ⟨_,(first n k r).2.2⟩

theorem movingAlarm (k : Covered s w.length) :
    detector.eventually ((s.code n).row (input n w)) ↔ ∃ i,
      (s.sender n w).RawReport (Fast.shape prog) 1 i 0 :=
  (sourceAlarm n k).trans ((s.build n w).observed _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
