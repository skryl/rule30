import Rule30.WatchHeadCanalCadenceClock

/-! A path consists of actual raw-header Queue moves. The times
in its witness are derived from their decoded durations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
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

variable (n k : Nat) (a b c : Bool)

theorem live :
    ∃ u, Path (sender n k a b c) 0 (turn k a b) u :=
  path (loaded n k a b c) (history k a b c).2.1 ((sender n k a b c).start rfl)

theorem busy (r : Nat) :
    ∃ u, Path (sender n (k+1) false b false) 0 (size (k+1)+7*r) u :=
  path (loaded n (k+1) false b false) (activeForever k b r).2.1
    ((sender n (k+1) false b false).start rfl)

theorem endPoint (p : Path (sender n k a b c) 0 (turn k a b) u) :
    let x := sender n k a b c
    x.State (visit (arrival k a b c)) u ∧
    x.E+u=launch (3*turn k a b) (arrival k a b c) := by
  intro x
  have z := p.run (loaded n k a b c)
  have g := z.endState (x.start (w:=tape k a b c) rfl)
  have q := z.edge (w:=tape k a b c) rfl
  change x.State (iterateSource CTS.next (source k a b c) (turn k a b)) u at g
  change x.E+u=launch _ (iterateSource CTS.next (source k a b c) (turn k a b)).tape at q
  rw [(history k a b c).1] at g q
  exact ⟨g,q⟩

theorem earlierMoves (p : Path (sender n k a b c) 0 (turn k a b) u) (q : i<turn k a b) :
    let x := sender n k a b c
    ∃ m d, 0<d ∧ m+d≤u ∧ x.State (iterateSource CTS.next (source k a b c) i) m ∧
      x.RawMove (Fast.shape prog) (x.row m) d ∧ ¬x.Mark 7 6 (x.row m) := by
  intro x
  obtain ⟨m,d,_,v,y,r,z⟩ := p.previous (loaded n k a b c)
    (x.start (w:=tape k a b c) rfl) q
  exact ⟨m,d,v,y,r,z,mt (x.mark (p:=goal) r).mpr (earlier k a b c q).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cadence
