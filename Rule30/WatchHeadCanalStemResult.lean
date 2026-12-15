import Rule30.WatchHeadCanalStemDelay

/-! Positive control. An unbounded alternating appendant
retains all six ordinary decisions and both generated report
times. The two growing misses consume the extended appendant. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Compass.Pulse (Word)

variable (n m : Nat) (a b c : Bool)

theorem front (v : Word) :
    Batch (source 0 v a b false) 3 (onThree 0 v (if b then [true] else [])) := by
  constructor
  · cases a <;> cases b <;> rfl
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with k|k|k <;> rw [k] <;>
    cases a <;> cases b <;> exact decode rfl

theorem answer (h : Sprout.Valid b c) : marked 0 (even m) a b c ↔ b=true := by
  cases b
  · refine iff_of_false ?_ (by decide)
    cases c
    · exact (front a false _).absent rfl
    rintro ⟨i,g⟩
    exact (endless 0 m a i).2 g
  have e : c=false := h.resolve_left (by decide)
  subst c
  exact iff_of_true ⟨3,((front a true _).found ⟨rfl,rfl⟩).1⟩ rfl

def clock := (board n a b c).clock (2*m+3)

theorem loaded : (clock n m a b c).Loaded (prog 0 (even m)) := by
  rw [evenData]
  have q := (board n a b c).loaded (2*m+3) 0 0
  rw [Nat.zero_add] at q
  exact q

theorem works (h : Sprout.Valid b c) :
    let x := (encode n (2*m+3)).row [a,b,c]
    let q := clock n m a b c
    x=q.x ∧ q.Loaded (prog 0 (even m)) ∧
    (Watched.alarm.eventually x ↔ marked 0 (even m) a b c) ∧
    (Watched.alarm.eventually x ↔ ∃ j,q.RawReport [0,1,4*m+8,0] 3 j 0) ∧
    (b=true → Watched.Control.First x (Sprout.stamp n a)) := by
  intro x q
  have e : Watched.alarm.eventually x ↔ marked 0 (even m) a b c := by
    unfold x
    rw [installed,answer m a b c h]
    cases b
    · exact iff_of_false (silent n a c _) (by decide)
    have l : c=false := h.resolve_left (by decide)
    subst c
    exact iff_of_true ⟨_,(report n a _).1⟩ rfl
  have z : marked 0 (even m) a b c ↔ ∃ j,q.RawReport (Fast.shape (prog 0 (even m))) 3 j 0 :=
    q.rawObserver (p:=goal 0 (even m)) (w:=[a,b,c]) (loaded n m a b c) rfl
  rw [evenShape] at z
  refine ⟨installed ..,loaded ..,e,e.trans z,?_⟩
  rintro rfl
  unfold x
  rw [installed,show c=false from h.resolve_left (by decide)]
  exact report ..

theorem unbounded (r : Nat) :
    let q := clock n m a false true
    let v := even m
    let k := 3+4*r
    ∃ j, k≤j ∧ Age.Run (prog 0 v) q 0 k j ∧
      q.State (onThree 0 v (blocks (total m r))) j ∧
      (current 0 v a false true k).tape.length=4*total m r ∧
      ¬Watched.alarm.eventually q.x := by
  intro q v k
  obtain ⟨j,l,w,g⟩ := (growing 0 m r a).launch (loaded n m a false true)
    (q.start (p:=prog 0 v) (w:=[a,false,true]) rfl)
  exact ⟨j,by unfold k;omega,w,g,grows 0 m r a,silent n a true _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
