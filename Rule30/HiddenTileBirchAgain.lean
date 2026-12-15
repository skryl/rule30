import Rule30.HiddenTileBirchLoop

/-! The same active stages and single-tap tests work arbitrarily
far along a recurrent feed. All later complete Queue readings
remain available after a veto. -/
namespace Rule30.HiddenTile.Birch
open Reed (history)
open Mast (reading writing site)
open Ruler (frame)

variable {f : Feed} {x : Row} {n p : Nat}

theorem Aligned.samples (s : Aligned x f n) :
    let q := Reed.launchClock (f n).1 (f n).2
    run x 700 0=(f n).1 ∧ run x 4701 0=(f n).2 ∧
    (detector.fires (run x 709) ↔ q.Mark 2 0 (frame x 0)) ∧
    (detector.fires (run x 4710) ↔ q.Mark 2 0 (frame x (2*
      Rotor.Front.Pair.Compass.Queue.Flare.Retry.last (f n).1 (f n).2))) := by
  have r := s.ready
  refine ⟨(r.agree 700 0 (by decide) (by decide)).trans (Reed.firstRead _ _ 0 (by decide)).1,
    (r.agree 4701 0 (by decide) (by decide)).trans (Reed.lastRead _ _ 0).1,?_,?_⟩
  · exact (r.reports (waiting _ _) 709 (by decide)).trans
      ((firstSample _ _).trans r.marks.1.symm)
  exact (r.reports (waiting _ _) 4710 (by decide)).trans
    ((lastSample _ _).trans r.marks.2.symm)

def Survives (x : Row) (f : Feed) (n d j : Nat) :=
  (∀ t,t<period → (detector.fires (history x d j t) ↔ first (f n).1 t)) ∧
  Aligned (history x d j period) f (n+1) ∧
  ∀ k t,t<period → (detector.fires (history x d j (period+(period*k+t))) ↔
    hit (f (n+1+k)).1 (f (n+1+k)).2 t)

theorem Aligned.veto {d j u : Nat} (s : Aligned x f n) (e : (f n).2=true)
    (l : d≤4225) (v : Reed.veto (f n).1 (Reed.seed (f n).1 true) d j u=true)
    (h : (f n).1=true → Keeps d j) : Survives x f n d j := by
  have r := s.ready
  rw [e] at r
  have q := edited l v (ordinary (f n).1 true)
  have z : Aligned (history x d j period) f (n+1) := r.editNext (by omega) q
  refine ⟨?_,z,?_⟩
  · intro t g
    by_cases b : t<4711
    · have a : Ready (chain [((f n).1,true)]) (f n).1 true (chain []) :=
        fun _ _ => rfl
      rw [congruent (fun i m w => r.editAgree _ _ _ _ (by omega) (by omega))]
      have y := (a.veto l v h).1 t g
      rwa [congruent (fun i m w => a.editAgree _ _ _ _ (by omega) (by omega))] at y
    exact iff_of_false (r.editQuiet (by omega) q (waiting _ _) (by omega) g)
      (by rintro ⟨_,k,m,u⟩;omega)
  intro k t l'
  rw [editResume _ _ _ _ _ (by unfold period;omega)]
  exact z.reports k t l'

theorem Aligned.writer (s : Aligned x f n) (e : (f n).2=true) :
    Survives x f n (writing (f n).1) (site (f n).1) :=
  s.veto e (by cases (f n).1 <;> decide) (Reed.writerCheck _)
    (by intro u;rw [u];exact keepWrite)

theorem Aligned.generated (s : Aligned x f n) (e : (f n).2=true) :
    Survives x f n (reading (f n).1) 849 :=
  s.veto e (by cases (f n).1 <;> decide) (Reed.childCheck _)
    (by intro u;rw [u];exact childHot)

theorem recurring (g : Repeats f n p) :
    ∃ c : Encoding,∀ w i,Aligned (run (c.row w) (period*i)) (prepend (firstJob w) f) i := by
  obtain ⟨a,d,l,_,h⟩ := rearm g
  refine ⟨loopCode f a d l,?_⟩
  intro w i
  simpa only [Nat.zero_add] using (h w).later i

end Rule30.HiddenTile.Birch
