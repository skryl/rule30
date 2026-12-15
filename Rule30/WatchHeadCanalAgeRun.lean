import Rule30.WatchHeadCanalAgePrefix
import Rule30.CompassQueueFastRaw

/-! Apply rigidity to actual Queue paths with either header format.
Two clocks can have different encodings, tap positions and rows. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
open Compass.Pulse (Word)
open CTS (Program)
open Fast (Clock)

def valid (p : Program) (c : Clock) (u d : Nat) :=
  (c.Enabled p ∧ Latch.Scan.command p c u d) ∨
  (c.Loaded p ∧ c.RawMove (Fast.shape p) (c.row u) d)

inductive Run (p : Program) (c : Clock) : Nat → Nat → Nat → Prop where
  | ready (t : Nat) : Run p c t 0 t
  | step {t d k u : Nat} : valid p c t d → Run p c (t+d) k u → Run p c t (k+1) u

variable {p : Program} {c f : Clock} {w x : Word} {k l u t j : Nat}

theorem convert (a : c.Enabled p) (g : Latch.Scan.Path p c t k u) : Run p c t k u := by
  induction g with
  | ready => exact .ready _
  | step h _ ih => exact .step (.inl ⟨a,h⟩) ih

theorem raw (a : c.Loaded p) {mark : Nat}
    (h : c.RawReport (Fast.shape p) mark k t) :
    ∃ u, Run p c t k u ∧ c.Mark p.size mark (c.row u) := by
  induction k generalizing t with
  | zero =>
    rw [Fast.Clock.RawReport,show (Fast.shape p).length=p.size by simp [Fast.shape]] at h
    exact ⟨t,.ready _,h⟩
  | succ k ih =>
    rw [Fast.Clock.RawReport] at h
    obtain ⟨d,m,g⟩ := h
    obtain ⟨u,q,r⟩ := ih g
    exact ⟨u,.step (.inr ⟨a,m⟩) q,r⟩

private theorem correct {d : Nat} (a : valid p c t d) (e : c.E+t=launch j w) :
    ∃ b v, w=b::v ∧ d=cost p j b v := by
  cases w with
  | nil =>
    rcases a with ⟨_,j',b,v,q,_⟩|⟨_,j',b,v,q,_⟩
    all_goals have := ((c.parsed e ..).mp q).2; contradiction
  | cons b v =>
    refine ⟨b,v,rfl,?_⟩
    rcases a with ⟨h,m⟩|⟨h,m⟩
    · exact (c.move h e _).mp m
    exact (c.rawMove h e _).mp m

theorem Run.launch (g : Run p c t k u) (e : c.E+t=Queue.launch j w) :
    c.E+u=Queue.launch (j+3*k)
      (iterateSource CTS.next (Latch.Scan.state p j w) k).tape := by
  induction g generalizing j w with
  | ready => simpa [iterateSource,Latch.Scan.state] using e
  | @step t d k u a _ ih =>
    obtain ⟨b,v,rfl,rfl⟩ := correct a e
    have h : c.E+(t+cost p j b v)=Queue.launch (j+3) (v++production p j b) := by
      rw [←Nat.add_assoc,e,(Queue.crossed p j b v).2]
    rw [iterateSource,Latch.Scan.advance,show j+3*(k+1)=j+3+3*k by omega]
    exact ih h

theorem Run.edge (g : Run p c 0 k u) (e : c.E=Queue.launch 0 w) : Age.edge p w k u := by
  have h := g.launch (j:=0) (w:=w) (by rw [Nat.add_zero,e])
  rwa [Nat.zero_add,Latch.Scan.start,e] at h

theorem Run.endState (g : Run p c t k u) {s : CTS.Config p} (a : c.State s t) :
    c.State (iterateSource CTS.next s k) u := by
  induction g generalizing s with
  | ready => exact a
  | step h _ ih =>
    apply ih
    rcases h with ⟨q,m⟩|⟨q,m⟩
    · exact ((c.transition q a).2 _ m).2
    exact ((c.rawTransition q a).2 _ m).2

theorem simultaneous (h : Run p c 0 k u) (g : Run p f 0 l t)
    (a : c.E=launch 0 w) (b : f.E=launch 0 x)
    (q : c.P=f.P) (r : c.P*u=f.P*t) :
    k=l ∧ w.take k=x.take k := by
  rw [←q] at r
  have e := Nat.mul_left_cancel c.positive r
  subst t
  exact rigid (h.edge a) (g.edge b)

theorem generatedOnly (h : Run p c 0 k u) (g : Run p f 0 l t)
    (a : c.E=launch 0 w) (b : f.E=launch 0 x)
    (q : c.P=f.P) (r : c.P*u=f.P*t)
    (s : w.length≤k) (z : current p w k≠[]) : k=l ∧ w=x := by
  rw [←q] at r
  have e := Nat.mul_left_cancel c.positive r
  subst t
  exact forcedInput (h.edge a) (g.edge b) s z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age
