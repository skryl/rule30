import Rule30.WatchHeadCanalMoves

/-! One fixed encoding for each program, at any extra separation n.
After consuming the initial input the detector will eventually fire
exactly when the tape has a generated one at the front. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
open Compass.Pulse (Word)
open CTS (Program)
variable (p : Program) (n : Nat)

def slot (w : Word) : Slot := ⟨Queue.data p,3*w.length,duration p w,n⟩
def code := encode (slot p n)
def reader (w : Word) := (slot p n w).clock w

theorem installed (w : Word) : (code p n).row w=(slot p n w).row w := placed _ _

theorem table (w : Word) : (reader p n w).Enabled p :=
  (slot p n w).enabled p rfl w

theorem real (w : Word) :
    Path p (reader p n w) 0 w.length (duration p w) := by
  have q := path (table p n w) (j:=0) (u:=0) (w:=w) (v:=[]) (by rw [List.append_nil];rfl)
  simpa only [List.append_nil,show limit 0 w=3*w.length by simp [limit],Nat.zero_add] using q

theorem stateAtEnd (w : Word) :
    (reader p n w).State (result p w) (duration p w) :=
  ((real p n w).finish (table p n w) ((reader p n w).start rfl)).2

theorem allEarlier (w : Word) (i : Nat) (e : i<w.length) :
    ∃ r d, 0<d ∧ r+d≤duration p w ∧ (reader p n w).State
      (iterateSource CTS.next (CTS.initial p w) i) r ∧ command p (reader p n w) r d := by
  obtain ⟨u,d,_,a,b,q,f⟩ := (real p n w).earlier (table p n w)
    ((reader p n w).start rfl) e
  exact ⟨u,d,a,b,q,f⟩

theorem generation {w : Word} (h : 2≤w.length) :
    Watched.alarm.eventually ((code p n).row w) ↔ (result p w).tape.head?=some true := by
  rw [installed]
  exact (slot p n w).readAll (timing p w) (by change 4≤3*w.length;omega)

theorem target (q : Plan.Target) {w : Word} (h : 2≤w.length)
    (r : phase q.prog (3*w.length)=q.mark) :
    (Watched.alarm.eventually ((code q.prog n).row w) ↔ q.marked (result q.prog w)) ∧
    (q.marked (result q.prog w) ↔
      (reader q.prog n w).Mark q.prog.size q.mark.val
        ((reader q.prog n w).row (duration q.prog w))) := by
  refine ⟨?_,(reader q.prog n w).mark (p:=q) (stateAtEnd q.prog n w)⟩
  rw [generation _ _ h,Plan.Target.marked,finish]
  simp [state,r]

theorem written {w v : Word} {a : Bool} (h : (result p w).tape=a::v) :
    let s := slot p n w
    let c := reader p n w
    c.tap (3*w.length+1)=s.pin ∧
    c.row (duration p w) s.pin=a ∧
    run ((code p n).row w) s.time (s.base+31)=a := by
  have q := timing p w
  rw [h] at q
  obtain ⟨r,k⟩ := (slot p n w).sender (v:=v) q
  rw [(slot p n w).focus] at r
  rw [installed]
  exact ⟨(slot p n w).focus w,r,k⟩

theorem contrast {w v : Word} (h : (result p w).tape=true::v) :
    let s := slot p n w
    let c := reader p n w
    ∃ u, c.E+u=launch s.j (false::v) ∧ Rightmost (c.row s.u) (c.row u) s.pin := by
  let s := slot p n w
  have q : launch 0 w≤2^s.j := by
    simpa only [show limit 0 w=3*w.length by simp [limit]] using (Queue.range 0 w).2
  have f : launch 0 w≤launch s.j (false::v) := by
    rw [formula s.j]
    exact Nat.le_trans q (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le f
  have t := timing p w
  rw [h] at t
  refine ⟨u,e.symm,?_⟩
  have k := (s.clock w).contrast (n:=s.u) (j:=s.j) (w:=v) t
    (m:=u) e.symm
  rw [s.focus] at k
  exact k

theorem diagnostic {w v : Word} {a : Bool} (h : 2≤w.length)
    (q : (result p w).tape=a::v) (b : Bool) :
    let s := slot p n w
    Watched.alarm.eventually (trial (run ((code p n).row w) s.time) (s.base+31) b) ↔ b=true := by
  have t := timing p w
  rw [q] at t
  rw [installed]
  exact ((slot p n w).reading t (by change 4≤3*w.length;omega)).2.2 b

theorem first {w : Word} (h : 2≤w.length) (q : (result p w).tape.head?=some true) :
    let s := slot p n w
    Watched.Control.First ((code p n).row w) (s.time+(55+129*distance s.time n)) := by
  have t := timing p w
  cases g : (result p w).tape with
  | nil => simp [g] at q
  | cons b v =>
    simp [g] at q
    rw [g] at t
    rw [installed]
    exact ((slot p n w).reading t (by change 4≤3*w.length;omega)).2.1 q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
