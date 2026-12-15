import Rule30.WatchHeadCanalStemBoard
import Rule30.WatchHeadCanalStemLong

/-! Every late launch is a genuine physical Queue event. The
moving mark and its raw path coexist with permanent silence
of the western alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Compass.Pulse (Word)
open Fast (Clock)

theorem Batch.launch {c : Clock} {p : Nat} {v : Word} {x y : CTS.Config (prog p v)}
    {i k : Nat} (h : Batch x k y) (l : c.Loaded (prog p v)) (s : c.State x i) :
    ∃ j, i+k≤j ∧ Age.Run (prog p v) c i k j ∧ c.State y j := by
  induction k generalizing x i with
  | zero => exact ⟨i,by omega,.ready _,h.endAt ▸ s⟩
  | succ k ih =>
    obtain ⟨u,q⟩ := (c.rawTransition l s).1.mpr (h.live 0 (by omega)).1
    obtain ⟨r,t⟩ := (c.rawTransition l s).2 u q
    have g : Batch (CTS.next x) k y := ⟨h.endAt,fun m w => h.live (m+1) (by omega)⟩
    obtain ⟨j,a,b,d⟩ := ih g t
    exact ⟨j,by omega,.step (.inr ⟨l,q⟩) b,d⟩

def LiveMark (q : Clock) (p : Nat) (v : Word) (a : Bool) (k : Nat) :=
  q.RawReport (Fast.shape (prog p v)) 3 k 0 ∧
  (∀ i<k, ¬q.RawReport (Fast.shape (prog p v)) 3 i 0) ∧
  ∃ j, k≤j ∧ Age.Run (prog p v) q 0 k j ∧
    q.State (current p v a false true k) j ∧ q.Mark 4 3 (q.row j) ∧
    ¬q.Mark 4 3 (Fork.viewed q (3*k+1) (q.P*j) 0)

theorem actual {q : Clock} {p : Nat} {v w : Word} {a : Bool} {k : Nat}
    (h : Batch (source p v a false true) k (onThree p v (true::w)))
    (l : q.Loaded (prog p v)) (e : q.E=launch 0 [a,false,true]) :
    LiveMark q p v a k := by
  have s := q.start (p:=prog p v) (w:=[a,false,true]) e
  obtain ⟨j,r,g,u⟩ := h.launch l s
  have m : (goal p v).marked (onThree p v (true::w)) := ⟨rfl,rfl⟩
  have f := h.found m
  have b := q.rawMarkedStep (p:=goal p v) l s
  have t := g.endState s
  have y := g.launch (j:=0) (w:=[a,false,true]) (by rw [Nat.add_zero,e])
  rw [Nat.zero_add,Latch.Scan.start,←source,h.endAt] at y
  change q.E+j=Queue.launch (3*k) (true::w) at y
  exact ⟨(b k).mp f.1,fun i o z => f.2 i o ((b i).mpr z),j,by omega,g,t,
    (q.mark (p:=goal p v) u).mp m,Fork.noMark y
      (Fork.contrast (r:=3*k+1) (t:=q.P*j) (d:=0) (m:=j) rfl) _ _⟩

variable (n p m : Nat) (a : Bool)

theorem missed :
    let b := board n a false true
    let q := b.clock (p+1)
    LiveMark q p (stretch m true) a (date m) ∧
    ¬Watched.alarm.eventually q.x ∧
    (∀ (t : Nat) (i : Int), i<b.pin p-2+↑t → run q.x t i=run (b.row p) t i) := by
  intro b q
  exact ⟨actual (lateBatch p m a) (b.loadedPair p m true) rfl,
    silent n a true _,fun t i h => (b.trail p t i h).symm⟩

theorem occupied :
    let q := (board n a false true).clock (p+(2*m+1))
    LiveMark q p (odd m) a (date m) ∧ ¬Watched.alarm.eventually q.x := by
  intro q
  refine ⟨actual (oddBatch p m a) ?_ rfl,silent n a true _⟩
  rw [oddData]
  exact Base.loaded ..

theorem noDetector (d : Detector) (bound : Nat) :
    ∃ i>bound, ¬∀ u, d.eventually ((encode n (i+u.toNat)).row [a,false,true]) ↔
      ∃ j, (board n a false true).Test i i u j := by
  obtain ⟨i,h,r⟩ := (board n a false true).impossible a rfl d bound
  refine ⟨i,h,fun z => r ?_⟩
  intro u
  have q := z u
  rw [installed] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
