import Rule30.WatchHeadCanalTwinGateLineAlarm

/-! A single patch contains the source computation, the two late
column samples and an arbitrary number of westward stations.
The last two probes use one physical site, thirteen ticks apart. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
open Meter.Thirteen
open Link (near nearRun)
open Two (Data)
set_option Elab.async false

def encoded (p : Data) (e : Row) (n : Nat) := near (board p e) (-distance n)
def localView (y : Nat → Row) (n t : Nat) := near (y t) (distance n)
def instrument (p : Data) (e : Row) (n : Nat) (q : Probe) :=
  remote (board p e) (some q) n

def Edited (x : Row) (y : Nat → Row) (t : Nat) (j : Int) :=
  (∀i<t,y i=run x i) ∧ y t j=(!(run x t j)) ∧ (∀k,k≠j → y t k=run x t k) ∧
  ∀i,y (t+i)=run (y t) i

theorem input (p : Data) (e : Row) (n : Nat) :
    localView (run (encoded p e n)) n=run (board p e) := by
  funext i j
  rw [localView,encoded,nearRun,near,near,show -distance n+(distance n+j)=j by omega]

theorem measuredAt (p : Data) (e : Row) (n : Nat) (q : Probe) :
    run (encoded p e n) (tick (some q)) (distance n+site (some q))=label p q := by
  rw [encoded,nearRun,near,show -distance n+(distance n+site (some q))=site (some q) by omega]
  exact (mounted p e).mark q

theorem isolated (p : Data) (e : Row) (n : Nat) (q : Probe) :
    Edited (encoded p e n) (instrument p e n q) (tick (some q)) (distance n+site (some q)) := by
  have u : instrument p e n q (tick (some q))=near (shot (board p e) (some q)) (-distance n) :=
    resumed _ _ _ 0
  refine ⟨?_,?_,?_,?_⟩
  · intro i l
    rw [instrument,remote,path,if_pos l,encoded,nearRun]
  · rw [u,encoded,nearRun,near,near,shot,if_pos ⟨rfl,by omega⟩]
  · intro k g;rw [u,encoded,nearRun,near,near,shot,if_neg (by omega)]
  intro i;rw [u,nearRun,instrument,resumed]

theorem late (q : Probe) (a : Bool) : report a<tick (some q) := by
  cases q <;> cases a <;> decide +kernel

theorem columns (p : Data) (e : Row) (n : Nat) :
    let x := encoded p e n
    let d := distance n
    run x 87 (d+7)=(ports p).2 ∧ run x 129 (d-22)=(ports p).2 ∧
    run x 386 (d-21)=(p.1 == p.2) ∧ run x 399 (d-21)=(ports p).2 := by
  have l : label p Probe.early=(p.1 == p.2) := by
    rcases p with ⟨u,v⟩; cases u <;> cases v <;> decide +kernel
  exact ⟨(measuredAt p e n .gate).trans (by simp [label]),
    (measuredAt p e n .west).trans (by simp [label]),(measuredAt p e n .early).trans l,
    (measuredAt p e n .late).trans (by simp [label])⟩

theorem genuine (p : Data) (e : Row) (n : Nat) :
    let x := encoded p e n
    Correct (localView (run x) n) (ports p) ∧
    Answers (run x) (ports p).2 (1755+13*(ports p).1.toNat+1677*n) ∧
    ((∃i,Cycle.alarm (run x) i) ↔ Split.halt (ports p)) := by
  have h := mounted p e
  have a := h.answers none n
  rw [observed,show sends p none=(ports p).2 by simp [sends],
      show arrival n p none=1755+13*(ports p).1.toNat+1677*n by
        simp only [arrival,release,links];omega] at a
  dsimp only
  rw [input,Split.outcome]
  exact ⟨h.1.history.correct,a,a.1⟩

theorem opposite (p : Data) (e : Row) (n : Nat) (q : Probe) :
    let x := encoded p e n
    let y := instrument p e n q
    Edited x y (tick (some q)) (distance n+site (some q)) ∧
    (∀t≤report (ports p).1,y t=run x t) ∧
    Answers y (!(ports p).2) (arrival n p (some q)) ∧
    ((∃i,Cycle.alarm y i) ↔ ¬Split.halt (ports p)) := by
  have r := isolated p e n q
  have a := (mounted p e).answers (some q) n
  rw [show sends p (some q)=(!(ports p).2) by simp [sends]] at a
  exact ⟨r,fun _ l => r.1 _ (Nat.lt_of_le_of_lt l (late q _)),a,
    a.1.trans (by simp [Split.outcome])⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Line
