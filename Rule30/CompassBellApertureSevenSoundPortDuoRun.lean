import Rule30.CompassBellApertureSevenSoundPortDuoClock

/-! Genuine raw-table Queue paths and the two empty endpoints. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry
open Canal.Age (Run)
open Fast (Clock)

variable (a b : Bool)

theorem left :
    let c := clock a b
    c.parse (c.row 0) 0 (tape a b)=true ∧
    (∀ d,c.RawMove [1,2] (c.row 0) d ↔ d=first a b) := by
  intro c
  refine ⟨(c.parsed (n:=0) (j:=0) (u:=tape a b) rfl ..).mpr ⟨rfl,rfl⟩,?_⟩
  intro d
  have t := c.rawMove (loaded a b) (n:=0) (j:=0) (b:=a)
    (w:=if b then [true] else []) (by cases b <;> rfl) d
  have e : cost program 0 a (if b then [true] else [])=first a b := by
    cases a <;> cases b <;> rfl
  rwa [e] at t

theorem nextLaunch :
    (clock a b).E+first a b=Queue.launch 3 (source a b 1).tape := by
  cases a <;> cases b <;> rfl

theorem nextHead :
    let c := clock a b
    Run program c 0 1 (first a b) ∧
    c.parse (c.row (first a b)) 3 (source a b 1).tape=true ∧
    c.row (first a b) (c.tap 4)=b := by
  intro c
  refine ⟨?_,(c.parsed (nextLaunch a b) ..).mpr ⟨rfl,rfl⟩,(reads a b).2⟩
  refine .step (.inr ⟨loaded a b,((left a b).2 _).mpr rfl⟩) ?_
  rw [Nat.zero_add]
  exact .ready _

theorem child :
    let c := clock true false
    (source true false 1).tape=[false] ∧
    c.parse (c.row 33) 3 [false]=true ∧
    (∀ d,c.RawMove [1,2] (c.row 33) d ↔ d=24) ∧
    c.parse (c.row 49) 3 [true]=true ∧
    Rightmost (c.row 49) (c.row 33) (c.tap 4) ∧
    run (physical true false) 66 93=false := by
  intro c
  have u : c.E+33=Queue.launch 3 [false] := rfl
  have v : c.E+49=Queue.launch 3 [true] := rfl
  refine ⟨rfl,(nextHead true false).2.1,c.rawMove (loaded true false) u,
    (c.parsed v ..).mpr ⟨rfl,rfl⟩,c.contrast v u,?_⟩
  have h := (reads true false).2
  rw [second] at h
  exact h

theorem path : Run program (clock a false) 0 (index a) (strobe a) := by
  cases a
  · exact (nextHead false false).1
  exact .step (.inr ⟨loaded true false,((left true false).2 33).mpr rfl⟩)
    (.step (.inr ⟨loaded true false,(child.2.2.1 24).mpr rfl⟩) (.ready _))

theorem endLaunch : (clock a false).E+strobe a=Queue.launch (3*index a) [] := by
  cases a <;> rfl

theorem stopped :
    let c := clock a false
    let i := index a
    let u := strobe a
    c.State (source a false i) u ∧
    (∀ j v,c.parse (c.row u) j v=true ↔ j=3*i ∧ v=[]) ∧
    (∀ d,¬c.RawMove [1,2] (c.row u) d) ∧
    c.parse (c.row (u+2^rank a)) (3*i) [false]=true ∧
    Rightmost (c.row (u+2^rank a)) (c.row u) (c.tap (rank a)) := by
  intro c i u
  have h : c.State (source a false i) u :=
    (path a).endState (c.start (p:=program) (w:=tape a false) rfl)
  have e : c.E+(u+2^rank a)=Queue.launch (3*i) [false] := by
    unfold c u i
    cases a <;> rfl
  refine ⟨h,c.parsed (endLaunch a),?_,(c.parsed e ..).mpr ⟨rfl,rfl⟩,c.front ..⟩
  exact fun d g => (c.rawTransition (loaded a false) h).1.mp ⟨d,g⟩ (exhaustion a).2

private theorem more {c : Clock} {t u k d : Nat} (p : Run program c t k u)
    (m : Canal.Age.valid program c u d) : Run program c t (k+1) (u+d) := by
  induction p with
  | ready => exact .step m (.ready _)
  | step g _ ih => exact .step g (ih m)

theorem active (i : Nat) :
    let c := clock a true
    ∃ u, i≤u ∧ Run program c 0 i u ∧
      c.parse (c.row u) (3*i) (source a true i).tape=true ∧
      ∃ d,c.RawMove [1,2] (c.row u) d := by
  intro c
  have z (k u : Nat) (p : Run program c 0 k u) : ∃d,0<d ∧ c.RawMove [1,2] (c.row u) d := by
    have s : c.State (source a true k) u :=
      p.endState (c.start (p:=program) (w:=tape a true) rfl)
    obtain ⟨d,g⟩ := (c.rawTransition (loaded a true) s).1.mpr (nonempty a k)
    exact ⟨d,((c.rawTransition (loaded a true) s).2 d g).1,g⟩
  have q (k : Nat) : ∃u, k≤u ∧ Run program c 0 k u := by
    induction k with
    | zero => exact ⟨0,Nat.le_refl _,.ready _⟩
    | succ k ih =>
      obtain ⟨u,h,p⟩ := ih
      obtain ⟨d,l,g⟩ := z k u p
      exact ⟨u+d,by omega,more p (.inr ⟨loaded a true,g⟩)⟩
  obtain ⟨u,h,p⟩ := q i
  have e : c.E+u=Queue.launch (3*i) (source a true i).tape :=
    p.edge (w:=tape a true) rfl
  obtain ⟨d,_,g⟩ := z i u p
  exact ⟨u,h,p,(c.parsed e ..).mpr ⟨rfl,rfl⟩,d,g⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Duo
