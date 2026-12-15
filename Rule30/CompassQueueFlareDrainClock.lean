import Rule30.CompassQueueFlareDrainWave

/-!
One stationary receiver. At the clock of every source command, the
entire site-2 history records whether exhaustion has happened yet.
An observer can simply look for two consecutive zeros from tick zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
open Column
set_option Elab.async false

variable {d i j t : Nat}

/-- A common proof for the two physical layouts. -/
structure Receiver (board : Nat → Nat → Row) (distance stamp : Nat → Nat) : Prop where
  armed : ∀ d i,Armed (board d i) (site (distance d))
  increasing : ∀ {a b : Nat},a<b → stamp a<stamp b
  missed : ∀ {d i : Nat},i≤depth d →
    Heartbeat.breaks (board d i) (stamp (finish (depth d) i))
  silent : ∀ d,¬rings (board d (depth d+1))

namespace Receiver
variable {x : Nat → Nat → Row} {n f : Nat → Nat} (layout : Receiver x n f)
include layout

theorem byStep (h : i≤depth d+1) (j : Nat) :
    CTS.halted (state (data d i) j) ↔
      ∃ t≤f j, Heartbeat.lost (x d i) t := by
  rw [data,exhausted h]
  constructor
  · rintro ⟨l,b⟩
    refine ⟨_,?_,(layout.missed l).1⟩
    rcases Nat.eq_or_lt_of_le b with r|r
    · rw [r];exact Nat.le_refl _
    exact Nat.le_of_lt (layout.increasing r)
  rintro ⟨t,b,a⟩
  have l : i≤depth d := by
    by_cases u : i≤depth d
    · exact u
    rw [show i=depth d+1 by omega] at a
    exact False.elim (layout.silent d ((Heartbeat.event (layout.armed ..)).mp ⟨t,a⟩))
  refine ⟨l,Nat.le_of_not_gt ?_⟩
  intro e
  exact Heartbeat.incompatible a ((layout.missed l).2 t a.1 (Nat.lt_of_le_of_lt b (layout.increasing e)))

theorem timed (h : i≤depth d+1) (t : Nat) :
    Heartbeat.breaks (x d i) t ↔
    ∃ j, Exhaust (data d i) j ∧ t=f j := by
  constructor
  · intro e
    have l : i≤depth d := by
      by_cases u : i≤depth d
      · exact u
      rw [show i=depth d+1 by omega] at e
      exact False.elim (layout.silent d ((Heartbeat.event (layout.armed ..)).mp ⟨_,e.1⟩))
    have a := ((Heartbeat.first_miss (layout.armed ..)).mp e).unique ((Heartbeat.first_miss (layout.armed ..)).mp (layout.missed l))
    exact ⟨_,exhaustion l,by omega⟩
  rintro ⟨j,⟨a,e⟩,rfl⟩
  obtain ⟨l,u⟩ := (exhausted h).mp a
  have r : j=finish (depth d) i := by
    by_cases f : finish (depth d) i<j
    · exact False.elim (e _ f (exhaustion l).1)
    omega
  rw [r]
  exact layout.missed l

theorem correct (h : i≤depth d+1) :
    let w := data d i
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ ∃ t,Heartbeat.lost (x d i) t) ∧
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ detects (x d i)) ∧
    (∀ t,Heartbeat.breaks (x d i) t ↔ ∃ j,Exhaust w j ∧ t=f j) := by
  have a : Halts CTS.next CTS.halted (CTS.initial program (data d i)) ↔
      ∃ t,Heartbeat.lost (x d i) t := by
    rw [data,language h]
    constructor
    · intro l;exact ⟨_,(layout.missed l).1⟩
    rintro ⟨t,g⟩
    by_cases z : i≤depth d
    · exact z
    rw [show i=depth d+1 by omega] at g
    exact False.elim (layout.silent d ((Heartbeat.event (layout.armed ..)).mp ⟨_,g⟩))
  exact ⟨a,a.trans (Heartbeat.local_test (layout.armed ..)),timed layout h⟩

end Receiver

def specification : Receiver board distance stamp :=
  ⟨armed,increasing,missed,silent⟩

theorem byStep (h : i≤depth d+1) (j : Nat) :
    CTS.halted (state (data d i) j) ↔
      ∃ t≤stamp j, Heartbeat.lost (board d i) t :=
  specification.byStep h j

theorem timed (h : i≤depth d+1) (t : Nat) :
    Heartbeat.breaks (board d i) t ↔
    ∃ j, Exhaust (data d i) j ∧ t=stamp j :=
  specification.timed h t

theorem correct (h : i≤depth d+1) :
    let w := data d i
    let x := code.row w
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ ∃ t,Heartbeat.lost x t) ∧
    (Halts CTS.next CTS.halted (CTS.initial program w) ↔ detects x) ∧
    (∀ t,Heartbeat.breaks x t ↔ ∃ j,Exhaust w j ∧ t=stamp j) :=
  specification.correct h

theorem range (d : Nat) :
    (∀ i,(data d i).length=9*d+7) ∧
    (∀ i≤depth d, Exhaust (data d i) (finish (depth d) i) ∧
      Heartbeat.breaks (board d i) (stamp (finish (depth d) i))) ∧
    (∀ i j,i<j → stamp (finish (depth d) i)<stamp (finish (depth d) j)) ∧
    (∀ j,¬CTS.halted (state (data d (depth d+1)) j)) ∧
    (∀ t,run (board d (depth d+1)) t 2=Heartbeat.high 0 t) :=
  ⟨width d,fun _ h => ⟨exhaustion h,missed h⟩,fun _ _ h => increasing (distinct _ h),
    Drain.quiet _,intact d⟩

theorem exampleCoordinates :
    (data 0 0,data 0 1,data 0 2)=
      ([false,false,true,false,false,true,true],
       [false,false,true,true,false,true,false],
       [false,false,true,true,false,true,true]) ∧
    (finish (depth 0) 0,finish (depth 0) 1)=(19,22) ∧
    (stamp 19,stamp 22)=(1755,2041) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drain
