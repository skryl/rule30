import Rule30.TrackLyricWestStationStep

/-! A one-pass reader of a single absolute column. After k+1 pairs
its flag is set exactly for computations empty by command k. At a
new report the matching physical Queue launch genuinely occurred.
The column measurement can precede the moving clearance it predicts. -/
namespace Rule30.TrackLyric.West.Station
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1300

def register (p : CTS.Program) (s : Nat → Bool) : Nat → Option Clock
  | 0 => some (.scan 0 0)
  | k+1 => (register p s k).bind (step p k (pair p s k))

def halted (p : CTS.Program) (s : Nat → Bool) (k : Nat) := register p s (k+1)=none
def alarm (p : CTS.Program) (s : Nat → Bool) (t : Nat) : Prop :=
  ∃k,t=time p (3*k+2) ∧ register p s k≠none ∧ halted p s k
def reports (p : CTS.Program) (x : Row) := ∃t,alarm p (column x) t
def trace (p : CTS.Program) (w : Word) := column ((Queue.code p).row w)

variable {p : CTS.Program} {w : Word} {k j t : Nat} {c : Clock} {s : Nat → Bool}

theorem sticky (h : register p s k=none) (a : k≤j) : register p s j=none := by
  induction a with
  | refl => exact h
  | step _ ih => rw [register,ih];rfl

theorem running (p : CTS.Program) (w : Word) (k : Nat) :
    (register p (trace p w) k=none ∧ line p w k=[]) ∨
      ∃c t,register p (trace p w) k=some c ∧ ready p w k c ∧ opening p w k t := by
  induction k with
  | zero => exact .inr ⟨_,0,rfl,boot p w,.start⟩
  | succ k ih =>
    rcases ih with ⟨r,h⟩|⟨c,t,r,g,o⟩
    · exact .inl ⟨sticky r (by omega),Classical.byContradiction fun y =>
        Nat.not_lt_of_le (Nat.le_succ k) (Empty.beforeEnd y h)⟩
    rw [register,r]
    cases e : line p w k with
    | nil =>
      exact .inl ⟨empty g e,Classical.byContradiction fun y =>
        Nat.not_lt_of_le (Nat.le_succ k) (Empty.beforeEnd y e)⟩
    | cons a u => exact .inr (next o g e)

theorem state (r : register p (trace p w) k=some c) :
    ready p w k c ∧ ∃t,opening p w k t := by
  rcases running p w k with ⟨s,_⟩|⟨d,t,s,g,o⟩
  · rw [r] at s;contradiction
  rw [r] at s
  obtain rfl := Option.some.inj s
  exact ⟨g,t,o⟩

theorem contact (r : register p (trace p w) k=some c) (o : opening p w k t) :
    let x := sample p w k
    read p k (base (settle p k x c)) x=read p k (t/period p) x :=
  (chosen (resolve (state r).1)).trans (genuine o).symm

theorem byCommand (p : CTS.Program) (w : Word) (k : Nat) :
    halted p (trace p w) k ↔ line p w k=[] := by
  rcases running p w k with ⟨r,h⟩|⟨c,t,r,g,o⟩
  · exact iff_of_true (sticky r (by omega)) h
  rw [halted,register,r]
  cases e : line p w k with
  | nil => exact iff_of_true (empty g e) rfl
  | cons a u =>
    obtain ⟨d,_,h,_⟩ := next o g e
    change step p k (sample p w k) c=none ↔ _
    rw [h]
    simp

theorem first (h : halted p s k) : ∃j,j≤k ∧ register p s j≠none ∧ halted p s j := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,by simp [register],h⟩
  | succ k ih =>
    by_cases r : register p s (k+1)=none
    · obtain ⟨j,l,b,d⟩ := ih r
      exact ⟨j,by omega,b,d⟩
    exact ⟨_,Nat.le_refl _,r,h⟩

theorem actual (h : alarm p (trace p w) t) :
    ∃k u,t=time p (3*k+2) ∧ opening p w k u ∧ line p w k=[] := by
  obtain ⟨k,e,r,v⟩ := h
  cases z : register p (trace p w) k with
  | none => contradiction
  | some c =>
    obtain ⟨u,o⟩ := (state z).2
    exact ⟨_,u,e,o,(byCommand ..).mp v⟩

theorem unique {u : Nat} (h : alarm p s t) (b : alarm p s u) : t=u := by
  obtain ⟨k,rfl,l,g⟩ := h
  obtain ⟨j,rfl,m,d⟩ := b
  rcases Nat.lt_trichotomy k j with a|a|a
  · exact False.elim (m (sticky g a))
  · rw [a]
  exact False.elim (l (sticky d a))

theorem all (p : CTS.Program) (w : Word) :
    reports p ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨k,_,_,_,e⟩ := actual (w:=w) h
    exact ⟨k,e⟩
  rintro ⟨k,b⟩
  obtain ⟨j,_,r,h⟩ := first ((byCommand p w k).mpr b)
  exact ⟨_,j,rfl,r,h⟩

end Rule30.TrackLyric.West.Station
