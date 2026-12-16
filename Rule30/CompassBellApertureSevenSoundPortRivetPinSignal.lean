import Rule30.CompassBellApertureSevenSoundPortRivetPinHistory

/-! Either the natural read or its single-site intervention
drives both sensors. The arbitrary source is preserved above a
unit-speed frontier. The time and place of submission are inputs
to the preparation, never to the detectors. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Pin

def change (x : Row) (p : Int) (k i : Nat) :=
  if i<k then run x i else run (Sentry.flip (run x k) p) (i-k)

variable {x z : Row} {t n k : Nat} {p : Int}

theorem splice (h : Prepared x t n) (g : Prepared z t n) (l : k≤t)
    (e : run z k=Sentry.flip (run x k) p) : Follows (change x p k) z t n := by
  have q (i : Nat) (a : k≤i) : change x p k i=run z i := by
    rw [change,if_neg (by omega),←e,←run_add,show k+(i-k)=i by omega]
  refine ⟨g,?_,fun i u=>q i (by omega)⟩
  intro i u
  by_cases a : i<k
  · rw [change,if_pos a]
    exact h.follows.before i u
  rw [q i (by omega)]
  exact g.follows.before i u

theorem Prepared.self (h : Prepared x t n) : run (sample x (site t n) t n) t=run x t := by
  funext i
  by_cases a : i<site t n
  · exact ((installed t n (align x (site t n) t n)) i a).trans ((h i a).symm)
  simpa using frontier x (site t n) t n t (by omega) i (by omega)

theorem Prepared.reverse (h : Prepared x t n) :
    Verdict (change x (site t n) t) t n (!run x t (site t n)) := by
  let z := sample (Sentry.flip x (site t n-↑t)) (site t n) t n
  have g : Prepared z t n := installed _ _ _
  have e : run z t=Sentry.flip (run x t) (site t n) := by
    unfold z;rw [diagnostic,h.self]
  have a := (splice h g (Nat.le_refl t) e).result
  have c (u : Row) (m : Int) : Sentry.flip u m m=(!u m) := by rw [Sentry.flip,Tower.trial,if_pos rfl]
  rw [e,c] at a
  exact a

theorem Prepared.result (h : Prepared x t n) :
    Verdict (run x) t n (run x t (site t n)) ∧
    (Sound.alarmBit.eventually x ↔ run x t (site t n)=true) ∧
    ((∃i,Meter.Thirteen.alarm (run x) i) ↔ run x t (site t n)=true) :=
  ⟨h.follows.result,h.follows.result.exact⟩

theorem solve (x : Row) (d : Int) (t n : Nat) :
    let y:=sample x d t n
    Lower y (533*↑(n+1:Nat)) 8 ∧
    (∀u≤t,∀i≥d-↑t+↑u,run y u (i-d+site t n)=run x u i) ∧
    Verdict (run y) t n (run x t d) ∧
    Verdict (change y (site t n) t) t n (!run x t d) ∧
    (Sound.alarmBit.eventually y ↔ run x t d=true) ∧
    ((∃i,Meter.Thirteen.alarm (run y) i) ↔ run x t d=true) := by
  have h : Prepared (sample x d t n) t n := installed _ _ _
  have a := h.result
  have b := h.reverse
  rw [submit] at a b
  exact ⟨h.initial,frontier x d t n,a.1,b,a.2⟩

theorem Prepared.now (h : Prepared x 0 n) : Verdict (run x) 0 n (x (site 0 n)) :=
  h.follows.result

theorem one (x : Row) (n : Nat) (h : Prepared x 0 n) :
    Verdict (run x) 0 n (x (site 0 n)) ∧
    Verdict (run (Sentry.flip x (site 0 n))) 0 n (!x (site 0 n)) := by
  have g : Prepared (Sentry.flip x (site 0 n)) 0 n := by
    intro i l
    change Sentry.flip x (site 0 n) i=panel _ i
    change i<site 0 n at l
    rw [Sentry.flip,Tower.trial,if_neg (by omega)]
    exact h i l
  have aux (z : Row) (a : Prepared z 0 n) (v : z (site 0 n)=(!x (site 0 n))) :
      Verdict (run z) 0 n (!x (site 0 n)) := by
    rw [←v];exact a.now
  refine ⟨h.now,aux _ g ?_⟩
  rw [Sentry.flip,Tower.trial,if_pos rfl]

theorem unbounded (N : Nat) :
    ∃x : Row,∃m : Int,↑N<m ∧ (∀i≤(N:Int),x i=Sentry.flip x m i) ∧
    Rest (run x) ∧ N<first 0 N ∧ Ring (run (Sentry.flip x m)) 0 N := by
  have aux (x : Row) (h : Prepared x 0 N) (l : x (site 0 N)=false) :
      (∀i≤(N:Int),x i=Sentry.flip x (site 0 N) i) ∧ Rest (run x) ∧
      N<first 0 N ∧ Ring (run (Sentry.flip x (site 0 N))) 0 N := by
    have q := one x N h
    rw [l] at q
    refine ⟨?_,q.1,by unfold first laps;omega,q.2⟩
    intro i a
    rw [Sentry.flip,Tower.trial,if_neg (by unfold site base hops epoch;omega)]
  refine ⟨_,site 0 N,by unfold site base hops epoch;omega,aux _ (installed 0 N (fun _=>false)) ?_⟩
  exact above (fun _=>false) 0 N 0 (by decide) (site 0 N) (by omega)

end Pin

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
