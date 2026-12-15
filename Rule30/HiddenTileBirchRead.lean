import Rule30.HiddenTileBirchTap
import Rule30.HiddenTileBirchCode

/-! The active stages are genuine moving Queue readings. Each
successive wait uses a unique complete parse and the raw table
from the current stage. The same detector reports both marks. -/
namespace Rule30.HiddenTile.Birch
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock)
open Flare.Retry (middle child program target input)
open Reed (launchClock)
open Ruler (frame)

def Reads (q : Clock) (x : Row) (n j : Nat) (w : Word) :=
  q.parse (frame x (2*n)) j w=true ∧ q.table 1 (frame x (2*n))=[true]

variable {q : Clock} {x y : Row} {n j : Nat} {w : Word} {a b : Bool}

theorem Reads.mark (h : Reads q x n j w) :
    q.Mark 2 0 (frame x (2*n)) ↔ j/3%2=0 ∧ w.head?=some true := by
  constructor
  · rintro ⟨k,v,g,p⟩
    obtain ⟨rfl,rfl⟩ := Flare.Late.unique h.1 p
    exact ⟨g,rfl⟩
  rintro ⟨g,r⟩
  cases w with
  | nil => contradiction
  | cons u w =>
    have e : u=true := Option.some.inj r
    subst u
    exact ⟨j,w,g,h.1⟩

theorem Reads.duration (h : Reads q x n j (b::w)) (t : Nat) :
    q.RawMove [0,1] (frame x (2*n)) t ↔ t=cost program j b w := by
  have e : q.rawWait [0,1] (frame x (2*n)) j b w=cost program j b w := by
    rw [Fast.Clock.rawWait,show [0,1].sum=1 by rfl,h.2]
    change skip j b+2^(limit (j+3) w)*body
      (if b then Fast.fetchRaw (Fast.shape program) (Fast.raw program) j else [])=_
    rw [Fast.fetched]
    rfl
  constructor
  · rintro ⟨k,u,v,z,rfl⟩
    obtain ⟨rfl,g⟩ := Flare.Late.unique z h.1
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    exact e
  rintro rfl
  exact ⟨j,b,w,h.1,e.symm⟩

theorem Ready.start (r : Ready x a b y) :
    Reads (launchClock a b) x 0 0 [a,b] :=
  ⟨r.tape rfl (by decide) (by change 9≤12;decide),r.table 0 (by decide)⟩

theorem Ready.write (r : Ready x a b y) :
    Reads (launchClock a b) x (middle a) 3 [b] :=
  ⟨r.tape (Flare.Retry.secondAge 0 a b) (by cases a <;> decide) (by change 9≤12;decide),
    r.table _ (by cases a <;> decide)⟩

theorem Ready.read (r : Ready x a b y) :
    Reads (launchClock a b) x (Flare.Retry.last a b) 6 (child b) :=
  ⟨r.tape (Flare.Retry.finalAge 0 a b) (by cases a <;> cases b <;> decide)
    (by cases b <;> decide),r.table _ (by cases a <;> cases b <;> decide)⟩

theorem Ready.moves (r : Ready x a b y) (t : Nat) :
    let q := launchClock a b
    (q.RawMove [0,1] (frame x 0) t ↔ t=middle a) ∧
    (q.RawMove [0,1] (frame x (2*middle a)) t ↔ t=if b then 392 else 24) ∧
    ¬q.Mark 2 0 (frame x (2*middle a)) ∧
    (CTS.next (CTS.next (CTS.initial program (input a b)))).tape=child b := by
  refine ⟨(r.start.duration t).trans ?_,(r.write.duration t).trans ?_,?_,?_⟩
  · cases a <;> cases b <;> rfl
  · cases b <;> rfl
  · exact fun m => (by decide : ¬3/3%2=0) (r.write.mark.mp m).1
  cases a <;> cases b <;> rfl

theorem Ready.marks (r : Ready x a b y) :
    ((launchClock a b).Mark 2 0 (frame x 0) ↔ a=true) ∧
    ((launchClock a b).Mark 2 0 (frame x (2*Flare.Retry.last a b)) ↔ b=true) := by
  refine ⟨r.start.mark.trans ?_,r.read.mark.trans ?_⟩
  · simp
  cases b <;> decide

variable {es rs : List Job}

theorem State.samples (s : State (rs++(a,b)::es) x) :
    let z := run x (period*rs.length)
    let q := launchClock a b
    run z 700 0=a ∧ run z 4701 0=b ∧
    (detector.fires (run z 709) ↔ q.Mark 2 0 (frame z 0)) ∧
    (detector.fires (run z 4710) ↔ q.Mark 2 0 (frame z (2*Flare.Retry.last a b))) := by
  have r : Ready (run x (period*rs.length)) a b (chain es) := s.after.ready
  refine ⟨(r.agree 700 0 (by decide) (by decide)).trans (Reed.firstRead a b 0 (by decide)).1,
    (r.agree 4701 0 (by decide) (by decide)).trans (Reed.lastRead a b 0).1,?_,?_⟩
  · exact (s.after.reports 709 (by decide)).trans ((firstSample a b).trans r.marks.1.symm)
  exact (s.after.reports 4710 (by decide)).trans ((lastSample a b).trans r.marks.2.symm)

theorem State.transcript (s : State (rs++(a,b)::es) x) :
    let z := run x (period*rs.length)
    let q := launchClock a b
    Reads q z 0 0 [a,b] ∧ Reads q z (middle a) 3 [b] ∧
    Reads q z (Flare.Retry.last a b) 6 (child b) :=
  ⟨s.after.ready.start,s.after.ready.write,s.after.ready.read⟩

end Rule30.HiddenTile.Birch
