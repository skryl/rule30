import Rule30.TrackLyricWestProbeBoot

/-! A positive report at exactly the real terminal launch on the
unedited Queue. Preparation is driven by the stationary survey.
All subsequent visits are internal returns of the countdown. -/
namespace Rule30.TrackLyric.West.Probe
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400

def alarm (p : CTS.Program) (f : Nat → Pair) (t : Nat) :=
  ∃k n,found p f k ∧ t=Clock.boot p k+n ∧ ring p f (Clock.boot p k) n
def reports (p : CTS.Program) (x : Row) := ∃t,alarm p (signal x) t
def terminal (p : CTS.Program) (w : Word) (s : Nat) :=
  ∃k n,opening p w k (s+n) ∧ line p w k=[] ∧ ring p (trace p w) s n

variable {p : CTS.Program} {w v P : Word} {t s k u n : Nat}

theorem beginRun (o : opening p w 1 s) (a : Empty.expanded p w 1) : visit p w s 1 := by
  refine ⟨0,Nat.le_refl _,?_,a,?_⟩
  · rw [Nat.add_zero];exact o
  rw [clock]

theorem startup (P v : Word) :
    visit (table P) (true::v) (Clock.boot (table P) (true::v).length) 1 := by
  obtain ⟨o,a⟩ := Clock.start P v
  exact beginRun o a

theorem progress (l : extent p w≤s) (z : w≠[]) (a : visit p w s 1) (k : Nat) :
    terminal p w s ∨ visit p w s (k+1) := by
  induction k with
  | zero => exact .inr a
  | succ k ih =>
    rcases ih with f|r
    · exact .inl f
    cases e : line p w (k+1) with
    | nil =>
      obtain ⟨n,o,y⟩ := endAt l r e
      exact .inl ⟨_,n,o,e,y⟩
    | cons b u => exact .inr (advance l z r e)

theorem correct (l : extent p w≤s) (z : w≠[]) (a : visit p w s 1)
    (b : ring p (trace p w) s n) : ∃k,opening p w k (s+n) ∧ line p w k=[] := by
  rcases progress l z a (n+1) with ⟨k,r,o,e,y⟩ | ⟨r,h,_,_,d⟩
  · rw [single b y]
    exact ⟨k,o,e⟩
  have := later d b
  omega

theorem complete (l : extent p w≤s) (z : w≠[]) (a : visit p w s 1)
    (e : Halts CTS.next CTS.halted (CTS.initial p w)) : terminal p w s := by
  obtain ⟨k,g⟩ := e
  rcases progress l z a k with y|r
  · exact y
  have d : line p w (k+1)=[] := Classical.byContradiction fun v =>
    Nat.not_lt_of_le (Nat.le_succ k) (Empty.beforeEnd v g)
  obtain ⟨n,o,b⟩ := endAt l r d
  exact ⟨_,_,o,d,b⟩

theorem actual (b : alarm (table P) (trace (table P) (true::v)) t) :
    ∃k,opening (table P) (true::v) k t ∧ line (table P) (true::v) k=[] := by
  obtain ⟨j,n,h,rfl,d⟩ := b
  obtain rfl := (learned ..).mp h
  exact correct (early P v) (by simp) (startup P v) d

theorem unique (a : alarm p (trace p w) t) (b : alarm p (trace p w) u) : t=u := by
  obtain ⟨i,n,h,rfl,r⟩ := a
  obtain ⟨j,m,g,rfl,d⟩ := b
  obtain rfl := (learned ..).mp h
  obtain rfl := (learned ..).mp g
  rw [single r d]

theorem universal (P w : Word) (a : ∃v,w=true::v) :
    let p := table P
    reports p ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  obtain ⟨v,rfl⟩ := a
  constructor
  · rintro ⟨t,b⟩
    obtain ⟨k,_,e⟩ := actual (P:=P) (v:=v) b
    exact ⟨k,e⟩
  intro e
  obtain ⟨_,n,_,_,b⟩ := complete (early P v) (by simp) (startup P v) e
  exact ⟨_,_,n,(learned ..).mpr rfl,rfl,b⟩

end Rule30.TrackLyric.West.Probe
