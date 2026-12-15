import Rule30.WatchHeadCanalTwice

/-! The first two complete generations can be selected for any
table. No marked instruction is used in installation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan.Rounds
open Compass.Pulse (Word)
open CTS (Program)
variable (p : Program) (n : Nat)

def slot (w : Word) : Slot := ⟨Queue.data p,3*count p w,ticks p w,n⟩
def code := encode (slot p n)
def reader (w : Word) := (slot p n w).clock w

theorem installed (w : Word) : (code p n).row w=(slot p n w).row w := placed _ _

theorem table (w : Word) : (reader p n w).Enabled p := (slot p n w).enabled p rfl w

theorem real (w : Word) : Path p (reader p n w) 0 (count p w) (ticks p w) :=
  doublePath p (table p n w) rfl

theorem atEnd (w : Word) : (reader p n w).State (outcome p w) (ticks p w) :=
  ((real p n w).finish (table p n w) ((reader p n w).start rfl)).2

theorem earlier (w : Word) (i : Nat) (e : i<count p w) :
    ∃ r d, 0<d ∧ r+d≤ticks p w ∧ (reader p n w).State
      (iterateSource CTS.next (CTS.initial p w) i) r ∧ command p (reader p n w) r d := by
  obtain ⟨u,d,_,a,b,q,f⟩ := (real p n w).earlier (table p n w)
    ((reader p n w).start rfl) e
  exact ⟨u,d,a,b,q,f⟩

theorem exact {w : Word} (h : 2≤count p w) :
    Watched.alarm.eventually ((code p n).row w) ↔ (outcome p w).tape.head?=some true := by
  rw [installed]
  exact (slot p n w).readAll (doubleTime p w) (by change 4≤3*count p w;omega)

theorem written {w v : Word} {a : Bool} (h : (outcome p w).tape=a::v) :
    let s := slot p n w
    let c := reader p n w
    c.tap (3*count p w+1)=s.pin ∧
    c.row (ticks p w) s.pin=a ∧
    run ((code p n).row w) s.time (s.base+31)=a := by
  have q := doubleTime p w
  rw [h] at q
  obtain ⟨r,k⟩ := (slot p n w).sender (v:=v) q
  rw [(slot p n w).focus] at r
  rw [installed]
  exact ⟨(slot p n w).focus w,r,k⟩

theorem contrast {w v : Word} (h : (outcome p w).tape=true::v) :
    let s := slot p n w
    let c := reader p n w
    ∃ u, c.E+u=launch s.j (false::v) ∧ Rightmost (c.row s.u) (c.row u) s.pin := by
  let s := slot p n w
  have q : launch 0 w≤2^s.j := by
    apply Nat.le_trans (Queue.range 0 w).2
    apply Nat.pow_le_pow_right (by decide)
    change limit 0 w≤3*count p w
    unfold limit count
    omega
  have f : launch 0 w≤launch s.j (false::v) := by
    rw [formula s.j]
    exact Nat.le_trans q (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le f
  have t := doubleTime p w
  rw [h] at t
  refine ⟨u,e.symm,?_⟩
  have k := (s.clock w).contrast (n:=s.u) (j:=s.j) (w:=v) t
    (m:=u) e.symm
  rw [s.focus] at k
  exact k

theorem diagnostic {w v : Word} {a : Bool} (h : 2≤count p w)
    (q : (outcome p w).tape=a::v) (b : Bool) :
    let s := slot p n w
    Watched.alarm.eventually (trial (run ((code p n).row w) s.time) (s.base+31) b) ↔ b=true := by
  have t := doubleTime p w
  rw [q] at t
  rw [installed]
  exact ((slot p n w).reading t (by change 4≤3*count p w;omega)).2.2 b

theorem first {w : Word} (h : 2≤count p w) (q : (outcome p w).tape.head?=some true) :
    let s := slot p n w
    Watched.Control.First ((code p n).row w) (s.time+(55+129*distance s.time n)) := by
  have t := doubleTime p w
  cases g : (outcome p w).tape with
  | nil => simp [g] at q
  | cons b v =>
    simp [g] at q
    rw [g] at t
    rw [installed]
    exact ((slot p n w).reading t (by change 4≤3*count p w;omega)).2.1 q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan.Rounds
