import Rule30.WatchHeadCanalGridInput

/-! Actual raw Queue moves up to every reached trial.
The witnesses for the moves are derived from the rows. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
open Compass.Pulse (Word)
open Fast (Clock)

inductive Path (x : Clock) : Nat → Nat → Nat → Prop where
  | ready (u : Nat) : Path x u 0 u
  | step {t d k u : Nat} :
      x.RawMove (Fast.shape prog) (x.row t) d → Path x (t+d) k u → Path x t (k+1) u

variable {s : CTS.Config prog} {x : Clock} {t k u i : Nat}

theorem Path.run (h : x.Loaded prog) (r : Path x t k u) : Age.Run prog x t k u := by
  induction r with
  | ready => exact .ready _
  | step g _ ih => exact .step (.inr ⟨h,g⟩) ih

theorem Path.monotone (r : Path x t k u) : t≤u := by
  induction r <;> omega

theorem Path.previous (h : x.Loaded prog) (r : Path x t k u) (g : x.State s t) (e : i<k) :
    ∃ m d, t≤m ∧ 0<d ∧ m+d≤u ∧ x.State (iterateSource CTS.next s i) m ∧
      x.RawMove (Fast.shape prog) (x.row m) d := by
  induction r generalizing s i with
  | ready => omega
  | step a v ih =>
    obtain ⟨l,q⟩ := (x.rawTransition h g).2 _ a
    cases i with
    | zero => exact ⟨_,_,Nat.le_refl _,l,v.monotone,g,a⟩
    | succ i =>
      obtain ⟨m,d,p,c,w,b,f⟩ := ih q (i:=i) (by omega)
      exact ⟨m,d,by omega,c,w,b,f⟩

theorem path (h : x.Loaded prog) (q : quiet s k=true) (g : x.State s t) :
    ∃ u, Path x t k u := by
  induction k generalizing s t with
  | zero => exact ⟨t,.ready _⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := x.rawTransition h g
    obtain ⟨d,e⟩ := a.mpr (passing q (by omega : 0<k+1)).1
    obtain ⟨u,p⟩ := ih (s:=CTS.next s) (by rw [quiet,Bool.and_eq_true] at q;exact q.2)
      (b d e).2
    exact ⟨u,.step e p⟩


variable {w : Word} {j : Nat}

theorem live (h : ready w j) (l : j<w.length) :
    ∃ u, Path (sender w) 0 (turn w.length j) u := by
  obtain ⟨_,_,_,e,_⟩ := history h l
  exact path (loaded w) e.2.1 ((sender w).start rfl)

theorem covered (p : Path (sender w) 0 (turn w.length j) u) :
    let a := sender w
    let y := iterateSource CTS.next (source w) (turn w.length j)
    a.State y u ∧ a.E+u=launch (3*turn w.length j) y.tape := by
  intro a y
  have g := p.run (loaded w)
  exact ⟨g.endState (a.start (w:=input w) rfl),g.edge (w:=input w) rfl⟩

theorem previous (h : ready w j) (l : j<w.length)
    (p : Path (sender w) 0 (turn w.length j) u) (q : i<turn w.length j) :
    let a := sender w
    ∃ m d, 0<d ∧ m+d≤u ∧ a.State (iterateSource CTS.next (source w) i) m ∧
      a.RawMove (Fast.shape prog) (a.row m) d ∧ ¬a.Mark 3 2 (a.row m) := by
  intro a
  obtain ⟨m,d,_,v,y,r,z⟩ := p.previous (loaded w) (a.start (w:=input w) rfl) q
  obtain ⟨_,_,_,e,_⟩ := history h l
  exact ⟨m,d,v,y,r,z,mt (a.mark (p:=goal) r).mpr (passing e.2.1 q).2⟩

theorem boundary (h : ready w j) (l : j<w.length)
    (p : Path (sender w) 0 (turn w.length j) u) :
    let a := sender w
    (a.Mark 3 2 (a.row u) ↔ w[j]?=some true) ∧
    (a.Mark 3 2 (a.row u) ↔ Edge.detector.fires (run a.x (time w.length j))) := by
  intro a
  have g := (a.mark (p:=goal) (covered p).1).symm.trans (aligned h l).2.2
  exact ⟨g.trans (request h),g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
